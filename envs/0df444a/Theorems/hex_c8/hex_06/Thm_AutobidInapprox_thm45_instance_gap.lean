-- Prove2me | Theorems.hex_c8.hex_06.Thm_AutobidInapprox_thm45_instance_gap
-- name    : AutobidInapprox.thm45_instance_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:55:08.959927+00:00
-- url     : https://prove2.me/theorems/c806e1a5-a511-565f-91ef-b2924edb3e40
-- title:
--   Theorem 4.5 reduction gap: revenue $\ge \mathrm{OPT}$ (YES) vs $\le 4\delta|\mathcal C|+\mathrm{OPT}$ (every sequence)
-- statement:
--   This is the revenue gap of the Section 4 reduction, the quantitative core of Theorem 4.5.
--
--   Take a label CSP with $d\ge1$ variables, label set $\Sigma$ with $s=|\Sigma|\ge2$, and a nonempty clause set $\mathcal C$. Fix constants $0<\delta\le1$ and $0<\epsilon<\tfrac12$, and set the parameters as in the proof of Theorem 4.5:
--
--   $$
--   M=\frac2\delta,\qquad \lambda=\frac{2d}{\delta},\qquad K=\frac{\lambda M(s-1)}{\epsilon},\qquad \eta=\frac{\delta|\mathcal C|}{d(sM+K)},\qquad \beta=\eta M .
--   $$
--
--   On the reduction instance (label assignment gadgets scaled by $\eta$, clause items valued $1+\epsilon$ by their clause autobidders and $1/M$ by their active labels), the following hold.
--
--   1. **Completeness.** For every labeling $z$ and every $T\ge1$ there is a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints (Definition 4.1) whose average revenue is at least the number of clauses satisfied by $z$. In particular, it can be made at least $\mathrm{OPT}(\mathcal C)$.
--   2. **Soundness.** Every second-price sequence satisfying the $\beta$-approximate time-average RoS constraints has
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Revenue}\bigl(\boldsymbol m^{(t)}\bigr)\le 4\delta|\mathcal C|+\bigl|\{C: z\text{ satisfies }C\}\bigr|\le 4\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)
--   $$
--   for some labeling $z$.
--
--   Combined with Feige's theorem (Theorem 4.2), this gives the inapproximability of Theorem 4.5. On satisfiable MaxCover instances the optimal sequence revenue is at least $|\mathcal C|$. On instances where every $q$-cover covers at most a $1-1/e+\delta'$ fraction, every sequence has revenue at most $(1-1/e+\delta'+4\delta)|\mathcal C|$. The ratio therefore approaches $e/(e-1)$.
--
--   The paper states the soundness constant as $3\delta|\mathcal C|$. The fourth $\delta|\mathcal C|$ accounts for the RoS slack $d|\Sigma|\beta$ of the label autobidders, which bound (16) omits.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (pp. 32-33, parameter choice M=2/delta, lambda=2d/delta, K=lambda M(|Sigma|-1)/eps, eta=delta|C|/(d(|Sigma|M+K)), beta=eta M; completeness and soundness), Section 4.1 (pp. 19-20)

import Mathlib
import Definitions.hex_6f.hex_f3.Def_AutobidInapprox_CspInstance
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The revenue gap of the Section 4 reduction** (arXiv:2602.09110v1, proof of Theorem 4.5,
pp. 32-33). Take a label CSP with `d ≥ 1` variables, `s = |Σ| ≥ 2` labels and `|C| ≥ 1` clauses,
constants `0 < δ ≤ 1` and `0 < ε < 1/2`, and the paper's parameters
`M = 2/δ`, `λ = 2d/δ`, `K = λM(s − 1)/ε`, `η = δ|C|/(d(sM + K))`, `β = ηM`. Then on the reduction
instance `cspInstance` (clause value `1 + ε`):
* (completeness) for every labeling `z` and every `T ≥ 1` there is a second-price sequence
  satisfying the `β`-approximate time-average RoS constraints with average revenue at least the
  number of clauses satisfied by `z`;
* (soundness) every such sequence has average revenue at most `4δ|C| + (number of clauses
  satisfied by some labeling z)`. -/
theorem thm45_instance_gap (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (hd : 1 ≤ d)
    (hs : 2 ≤ Fintype.card L) (hC : 1 ≤ Fintype.card ι) (cl : ι → Finset (Fin d × L))
    (δ ε : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (M lam K η β : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (Fintype.card L - 1) / ε)
    (hη : η = δ * Fintype.card ι / (d * (Fintype.card L * M + K))) (hβ : β = η * M) :
    (∀ (z : Fin d → L) (T : ℕ), 1 ≤ T →
      ∃ (m : ℕ → (Fin d × L) ⊕ ι → ℝ) (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ),
        (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x ∧
        ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) ≤
          (cspInstance d L ι cl η M K ε).seqRevenue T m x) ∧
    ∀ (T : ℕ) (m : ℕ → (Fin d × L) ⊕ ι → ℝ)
      (x : ℕ → (Fin d × L) ⊕ ι → (Fin d × Option L) ⊕ ι → ℝ),
      (cspInstance d L ι cl η M K ε).IsSecondPriceSeq T β m x →
      ∃ z : Fin d → L, (cspInstance d L ι cl η M K ε).seqRevenue T m x ≤
        4 * δ * Fintype.card ι +
          ((Finset.univ.filter (fun c => ∃ p ∈ cl c, z p.1 = p.2)).card : ℝ) := by
  sorry

end AutobidInapprox
