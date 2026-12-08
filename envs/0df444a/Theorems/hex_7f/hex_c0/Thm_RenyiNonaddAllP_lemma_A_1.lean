-- Prove2me | Theorems.hex_7f.hex_c0.Thm_RenyiNonaddAllP_lemma_A_1
-- name    : RenyiNonaddAllP.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:17:17.850085+00:00
-- url     : https://prove2.me/theorems/7fc06785-dcab-50f2-8803-aa177524780c
-- title:
--   Lemma A.1: $\max\operatorname{supp}\mu_{a,t}=\max_{u\in\mathcal D_{k,t}}\sum_ia_iu_i$
-- statement:
--   Let $k\ge1$ and $t\in(0,1)$. For every $a\in\mathbb R^k$,
--   $$\max\operatorname{supp}(\mu_{a,t})=\max_{u\in\mathcal D_{k,t}}\sum_{i=1}^ka_iu_i,\qquad(85)$$
--   where $\mu_{a,t}=\boxplus_{i=1}^k(D_{a_i/k}b_t)^{\boxplus k}$ (75).
--
--   Differences from the source:
--   - reading: free additive convolution ⊞ (law of x + y for free x, y in a tracial C*-probability space) → freeConv via the R-transform: the compactly supported probability measure with R_{µ⊞ν} = R_µ + R_ν near 0; reason: equivalent characterization for compactly supported measures, (74); Mathlib has no free probability
--   - encoding: max_{u∈D_{k,t}} (a maximum over a nonempty compact set) → sSup of the image; reason: attained maximum equals the supremum
--   - encoding: k fixed (dimension of C^k), t ∈ (0,1) (Appendix A-A d)) → 1 ≤ k, 0 < t < 1 as hypotheses; reason: the standing setting of Appendix A
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Lemma A.1, p. 15 (PDF 15)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
import Definitions.hex_ab.hex_d4.Def_RenyiNonaddAllP_RandomModel
import Definitions.hex_60.hex_ea.Def_RenyiNonaddAllP_Bodies
import Definitions.hex_60.hex_ff.Def_RenyiNonaddAllP_Antisym
import Definitions.hex_c4.hex_63.Def_RenyiNonaddAllP_FreeProb
import Definitions.hex_a6.hex_73.Def_RenyiNonaddAllP_Certificate

namespace RenyiNonaddAllP

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped Kronecker ComplexOrder

/-- **Lemma A.1** (arXiv:2607.15210v2, p. 15). For every `a ∈ ℝᵏ`,
`max supp(µ_{a,t}) = max_{u ∈ D_{k,t}} Σ_i a_i u_i` (85), `µ_{a,t} = ⊞_i (D_{a_i/k} b_t)^{⊞k}`. -/
theorem lemma_A_1 (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (a : Fin k → ℝ) :
    maxSupp (muAT k a t) = sSup ((fun u : Fin k → ℝ => ∑ i, a i * u i) '' Dkt k t) := by sorry

end RenyiNonaddAllP
