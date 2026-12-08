-- Prove2me | Theorems.hex_bd.hex_14.Thm_WangWildeExactCost_eq_35
-- name    : WangWildeExactCost.eq_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:36.776485+00:00
-- url     : https://prove2.me/theorems/bd14f741-a656-547c-9813-8c4a07e85a26
-- title:
--   Eq. (35) — $E_{\rm PPT}(\rho^c)=E_N(\rho^c)=\log_2\sum_{i,j}|c_{ij}|$ for maximally correlated states
-- statement:
--   For every maximally correlated state $\rho^c_{AB}=\sum_{i,j=0}^{d-1}c_{ij}|ii\rangle\langle jj|$ ($c=(c_{ij})$ a $d\times d$ density matrix, $d\ge1$),
--   $$E_{\rm PPT}(\rho^c_{AB})=E_N(\rho^c_{AB})=\log_2\Bigl(\sum_{i,j}|c_{ij}|\Bigr).$$
--
--   Differences from the source:
--   - encoding: 'a legitimate quantum state' Σ c_ij |i⟩⟨j| → c.PosSemidef ∧ c.trace = 1 on Fin d, d ≥ 1; reason: same instances
--   - encoding: κ-entanglements and costs in [0, ∞] (inf ∅ = ∞, log₂ 0 = −∞) → EReal values: infimum of an empty set = ⊤, log2E with log₂ 0 = ⊥ and log₂ ∞ = ⊤; reason: values can be infinite (Sec. VI.A); same instances
--   - reading: completely-PPT-preserving channel: P a channel and T_{B'} ∘ P ∘ T_B completely positive → P an IsTraceClassChannel and id_k ⊗ (T_{B'} ∘ P ∘ T_B) maps positive finitely supported kernels to positive kernels for every k; reason: in infinite dimension the partial transpose of a trace-class operator need not be trace class, so T∘P∘T is evaluated where it is defined (finitely supported inputs, which determine complete positivity of a normal map); identical in finite dimension
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eq. (35), p. 6

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels
import Definitions.hex_b7.hex_ae.Def_WangWildeExactCost_Kappa
import Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
import Definitions.hex_68.hex_f3.Def_WangWildeExactCost_Channels

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel)
open scoped ComplexOrder

namespace WangWildeExactCost

/-- **Eq. (35)** (arXiv:1809.09592v2, p. 6). For every maximally correlated state
`ρ^c = Σ_{i,j} c_{ij}|ii⟩⟨jj|` (Eq. (33), `c` a density matrix),
`E_PPT(ρ^c) = E_N(ρ^c) = log₂(Σ_{i,j} |c_{ij}|)`. -/
theorem eq_35 (d : ℕ) (hd : 1 ≤ d) (c : Matrix (Fin d) (Fin d) ℂ) (hc : c.PosSemidef)
    (htr : c.trace = 1) :
    stateCost (maxCorr d c) = logNeg (maxCorr d c) ∧
      logNeg (maxCorr d c) = ((Real.logb 2 (∑ i, ∑ j, ‖c i j‖) : ℝ) : EReal) := by sorry

end WangWildeExactCost
