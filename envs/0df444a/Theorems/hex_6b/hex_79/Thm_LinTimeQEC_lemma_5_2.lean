-- Prove2me | Theorems.hex_6b.hex_79.Thm_LinTimeQEC_lemma_5_2
-- name    : LinTimeQEC.lemma_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:44.711927+00:00
-- url     : https://prove2.me/theorems/6b7960b7-6679-5970-b1f5-eb2d5adf6dbd
-- title:
--   Lemma 5.2 (p. 27): sequential Z-error reduction, |ZRes + Z̃Res| ≤ |Zx|/((1/4 − ε)Δ1) ≤ 8|Zx|/Δ1 (corrected: stopping rule)
-- statement:
--   Let $\Delta_1,\Delta_2>0$, $\eta_1,\eta_2>0$, $\varepsilon\le1/8$ and $\rho$ be given. There are $\alpha,\beta,\gamma>0$ such that for all $n,m$ with $n=\rho m$, every $(n,m,\Delta_1,\Delta_2,\eta_1,\eta_2,\varepsilon,\varepsilon)$ lossless Z-graph, and all Z errors with $|Z_q|<\alpha n$ (95), $|Z_z|<\beta m$ (96), $|Z_x|<\gamma m$ (97), every output $\tilde Z_{Res}$ of a complete run of Algorithm 2 on $\sigma_x=Z_x+AZ_q+CZ_z$ satisfies $|Z_{Res}+\tilde Z_{Res}|\le\frac{|Z_x|}{(1/4-\varepsilon)\Delta_1}\le\frac{8|Z_x|}{\Delta_1}$ (98), where $Z_{Res}=Z_q+B^TZ_z$.
--
--   Differences from the source:
--   - correction: Algorithm 2 loops `while σ̃ ≠ σ` (line 4) and flips a qualifying bit if there is one → the run stops when the residual syndrome is zero or no bit qualifies; reason: counterexample to the printed loop: a single check-bit error (Xz = e_ℓ) on any Z-graph with Δ1, Δ2 ≥ 2 — no bit qualifies, the residual syndrome stays nonzero, and the printed loop never terminates; the proof of Lemma 5.1 (p. 26) itself stops "when there is no message bit for the algorithm to flip". See DISPROOF.md
--   - reading: "there exist small enough constants α, β, γ" → ∃ α β γ > 0 chosen before n, m and the graph, depending only on ρ = n/m, Δ1, Δ2, η1, η2 and the ε’s; reason: this is how Lemmas 4.1-4.2 and Section 7 use them; the proof’s constraints (81), (83), (85), (111) involve only these quantities
--   - reading: "the sequential error-reduction algorithm produces an approximation X̃Res" → the bound holds for the output of every complete run (the flipped bit is chosen arbitrarily); reason: the algorithm is nondeterministic (line 6 flips any qualifying bit) and the proof covers every choice
--   - reading: an (n, m, Δ1, Δ2, η1, η2, ε1, ε2) lossless Z-graph (degrees are integers, η’s are the expansion radii) → 0 < Δ1, 0 < Δ2, 0 < η1, 0 < η2; reason: lossless Z-graphs are only ever produced with positive degrees and η1, η2 > 0 (Theorems 3, 4); the bounds divide by Δi (undefined at 0) and the proof takes 0 < α ≤ η1, 0 < β ≤ η2
-- source:
--   arXiv:2603.04543v2, Lemma 5.2, p. 27

import Mathlib
import Definitions.hex_de.hex_a5.Def_LinTimeQEC_Pauli
import Definitions.hex_b8.hex_9e.Def_LinTimeQEC_ZGraph
import Definitions.hex_3e.hex_c4.Def_LinTimeQEC_Algorithms

set_option autoImplicit false

namespace LinTimeQEC

/-- **Lemma 5.2** (arXiv:2603.04543v2, p. 27). Consider the quantum error-reduction code built
from an `(n, m, Δ1, Δ2, η1, η2, ε, ε)` lossless Z-graph with `ε ≤ 1/8`. There are constants
`α, β, γ > 0` (depending only on `ρ = n/m`, `Δ1`, `Δ2`, `η1`, `η2`, `ε`) such that whenever the Z
errors satisfy `|Zq| < αn` (95), `|Zz| < βm` (96), `|Zx| < γm` (97), every run of the sequential
error-reduction algorithm for Z errors (Algorithm 2, stopping rule corrected) on
`σx = Zx + A·Zq + C·Zz` outputs `Z̃Res` with
`|ZRes + Z̃Res| ≤ |Zx|/((1/4 − ε)Δ1) ≤ 8|Zx|/Δ1` (98). -/
theorem lemma_5_2 (Δ1 Δ2 : ℕ) (hΔ1 : 0 < Δ1) (hΔ2 : 0 < Δ2) (η1 η2 ε ρ : ℝ)
    (hη1 : 0 < η1) (hη2 : 0 < η2) (hε : ε ≤ 1 / 8) :
    ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧
      ∀ (n m : ℕ), (n : ℝ) = ρ * m → ∀ G : LosslessZGraph n m Δ1 Δ2 η1 η2 ε ε,
      ∀ (Zq : Fin n → ZMod 2) (Zx Zz : Fin m → ZMod 2),
        (wt Zq : ℝ) < α * n → (wt Zz : ℝ) < β * m → (wt Zx : ℝ) < γ * m →
        ∀ out : Fin n → ZMod 2,
          G.toZGraph.Alg2Output (G.toZGraph.sigmaX Zx Zq Zz) out →
          (wt (G.toZGraph.zRes Zq Zz + out) : ℝ) ≤ wt Zx / ((1 / 4 - ε) * Δ1) ∧
            (wt Zx : ℝ) / ((1 / 4 - ε) * Δ1) ≤ 8 * wt Zx / Δ1 := by sorry

end LinTimeQEC
