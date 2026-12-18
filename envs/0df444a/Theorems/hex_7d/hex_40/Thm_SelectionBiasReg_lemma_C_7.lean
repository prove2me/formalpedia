-- Prove2me | Theorems.hex_7d.hex_40.Thm_SelectionBiasReg_lemma_C_7
-- name    : SelectionBiasReg.lemma_C_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:26.18641+00:00
-- url     : https://prove2.me/theorems/7d40bb63-e597-5068-aeeb-d5d407d1aa53
-- title:
--   Lemma C.7 — the construction satisfies Assumption 1 with $\sigma=c/H$, $L=6/c$
-- statement:
--   Let $H=2BR+1$, $\mu_X=D^\star$ and $\mu_Y$ uniform on $[-BR,BR+1]$. Then in the construction of Theorem C.4, $(F,D,Q)$ satisfy Assumption 1 with $\sigma=c/H$ and $L=6/c$ w.r.t. $\mu=\mu_X\times\mu_Y$.
--
--   Differences from the source:
--   - generalization: $D^\star$ has a density and $\mathrm{supp}(D^\star)=\mathcal X$ → $D^\star$ any probability measure on $\mathcal X$; reason: not used by the proof; specializes to the paper's construction
--   - encoding: $P(z)\le\mu_0(z)/\sigma$ on $\mathrm{supp}(P)$ → $P(A)\le\mu_0(A)/\sigma$ for measurable $A$; reason: same condition for laws with densities
--   - encoding: noise distributions with Lebesgue densities → tuples carry the density $q$ and the law $q\cdot\nu$; reason: the standing hypothesis of the paper's conditions; same instances
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Lemma C.7, p. 59

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_48.hex_40.Def_SelectionBiasReg_Regularity
import Definitions.hex_20.hex_10.Def_SelectionBiasReg_Constructions

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Lemma C.7 (Regularity of `(F, D, Q)`)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Lemma C.7, p. 59). In the construction of the proof of Theorem C.4, let
`H := 2BR + 1`, `μ_X := D⋆` and `μ_Y` the uniform distribution on `[−BR, BR + 1]`. Then `(F, D, Q)`
satisfy Assumption 1 with constants `σ := c/H` and `L := 6/c` with respect to `μ := μ_X × μ_Y`.

**Formalization Note.** `μ_X × μ_Y` is the product measure on `Xs × ℝ`; its marginals are `D⋆` and
`μ_Y`, as in the paper. The `σ`-smoothness of `D⋆` w.r.t. `μ_X = D⋆` is the source's (trivial)
first item. -/
theorem lemma_C_7 {d : ℕ} (Xs : Set (Rd d)) (η R B : ℝ) (f₀ : Xs → ℝ) (Dstar : Measure Xs)
    (hP : C4Params Xs η R B f₀ Dstar) :
    Assumption1 (c4F Xs B) {Dstar} (c4Q η) (Dstar.prod (unifOn (-(B * R)) (B * R + 1)))
      (cMid η / (2 * B * R + 1)) (6 / cMid η) := by sorry

end SelectionBiasReg
