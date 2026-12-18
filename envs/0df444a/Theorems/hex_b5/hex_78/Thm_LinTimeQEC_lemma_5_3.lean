-- Prove2me | Theorems.hex_b5.hex_78.Thm_LinTimeQEC_lemma_5_3
-- name    : LinTimeQEC.lemma_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:38.772083+00:00
-- url     : https://prove2.me/theorems/b57849e7-6730-56fe-8ddc-b1356369ddab
-- title:
--   Lemma 5.3 (p. 28): parallel X-error reduction by Algorithm 3 (corrected: nonzero error)
-- statement:
--   Let $\Delta_1,\Delta_2>0$, $\eta_1,\eta_2>0$, $\varepsilon_1,\varepsilon_2\le1/8$ with $\varepsilon_1<2/\Delta_1$, $\varepsilon_2<2/\Delta_2$, and $\rho$ be given. There are $\alpha,\beta,\gamma>0$ such that for all $n,m$ with $n=\rho m$, every $(n,m,\Delta_1,\Delta_2,\eta_1,\eta_2,\varepsilon_1,\varepsilon_2)$ lossless Z-graph and every nonzero X error with $|X_q|\le\alpha n$ (101), $|X_x|\le\beta m$ (102), $|X_z|\le\gamma m$ (103), Algorithm 3 on $\sigma_z=DX_x+BX_q+X_z$ gives, with $M=\max(|X_q|,|X_x|+|X_z|)$: $|X_q+\tilde X_q|<\frac{32}{\Delta_1}M$ (104), $|X_x+\tilde X_x|<\frac{32}{\Delta_2}M$ (105) and $|X_{Res}+\tilde X_{Res}|<32\big(\frac nm\frac{\Delta_1}{\Delta_2}+\frac1{\Delta_1}\big)M$ (106).
--
--   Differences from the source:
--   - correction: all X errors with |Xq| ≤ αn, |Xx| ≤ βm, |Xz| ≤ γm → the error (Xq, Xx, Xz) is nonzero; reason: at the zero error the algorithm flips nothing and both sides of (104)-(106) are 0, so the strict "<" fails (0 < 0); the excluded case is the zero error only; the strict bounds are kept. See DISPROOF.md
--   - reading: "there exist small enough constants α, β, γ" → ∃ α β γ > 0 chosen before n, m and the graph, depending only on ρ = n/m, Δ1, Δ2, η1, η2 and the ε’s; reason: this is how Lemmas 4.1-4.2 and Section 7 use them; the proof’s constraints (81), (83), (85), (111) involve only these quantities
--   - reading: an (n, m, Δ1, Δ2, η1, η2, ε1, ε2) lossless Z-graph (degrees are integers, η’s are the expansion radii) → 0 < Δ1, 0 < Δ2, 0 < η1, 0 < η2; reason: lossless Z-graphs are only ever produced with positive degrees and η1, η2 > 0 (Theorems 3, 4); the bounds divide by Δi (undefined at 0) and the proof takes 0 < α ≤ η1, 0 < β ≤ η2
-- source:
--   arXiv:2603.04543v2, Lemma 5.3, p. 28

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Lemma 5.3** (arXiv:2603.04543v2, p. 28; corrected: nonzero error). Consider the quantum
error-reduction code built from an `(n, m, Δ1, Δ2, η1, η2, ε1, ε2)` lossless Z-graph with
`ε1, ε2 ≤ 1/8`, `ε1 < 2/Δ1`, `ε2 < 2/Δ2`. There are constants `α, β, γ > 0` (depending only on
`ρ = n/m`, the degrees, the `η`'s and the `ε`'s) such that for every nonzero X error with
`|Xq| ≤ αn` (101), `|Xx| ≤ βm` (102), `|Xz| ≤ γm` (103), at the end of the parallel
error-reduction algorithm for X errors (Algorithm 3), with `M = max(|Xq|, |Xx| + |Xz|)`,
`|Xq + X̃q| < (32/Δ1) M` (104), `|Xx + X̃x| < (32/Δ2) M` (105) and
`|XRes + X̃Res| < 32((n/m)(Δ1/Δ2) + 1/Δ1) M` (106). -/
theorem lemma_5_3 (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε1 ε2 ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε1 : ε1 ≤ 1 / 8) (hε2 : ε2 ≤ 1 / 8)
    (hε1' : ε1 < 2 / Δ1) (hε2' : ε2 < 2 / Δ2) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε1 ε2,
      ∀ (Xq : Fin n → ZMod 2) (Xx Xz : Fin m → ZMod 2),
        ¬ (Xq = 0 ∧ Xx = 0 ∧ Xz = 0) →
        (wt Xq : ℝ) ≤ α * n → (wt Xx : ℝ) ≤ β * m → (wt Xz : ℝ) ≤ γ * m →
        (wt (Xq + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).2.1) : ℝ) <
            32 / Δ1 * max (wt Xq : ℝ) (wt Xx + wt Xz) ∧
          (wt (Xx + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).1) : ℝ) <
            32 / Δ2 * max (wt Xq : ℝ) (wt Xx + wt Xz) ∧
          (wt (G.toZGraph.xRes Xx Xq + (G.toZGraph.alg3 (G.toZGraph.sigmaZ Xx Xq Xz)).2.2) : ℝ) <
            32 * ((n : ℝ) / m * (Δ1 / Δ2) + 1 / Δ1) * max (wt Xq : ℝ) (wt Xx + wt Xz) := by sorry

end LinTimeQEC
