-- Prove2me | Theorems.hex_75.hex_d7.Thm_HKOT23_BHH_eliminate_one_coordinate
-- name    : HKOT23.BHH.eliminate_one_coordinate
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:37.195702+00:00
-- url     : https://prove2.me/theorems/75d7a9fa-82b8-5393-b3ab-18e957f5fec7
-- title:
--   Elimination of one coordinate by a two-level rotation
-- statement:
--   Let $\alpha$ be a finite index set and let $K\le\mathrm U(\mathbb C^\alpha)$ have all two-level rotations, in the sense of the project predicate $\mathrm{HasTwoLevelRotations}$. For distinct $i,j\in\alpha$ and any $v\in\mathbb C^\alpha$, there is $W\in K$ such that
--   $$(Wv)_j=0.$$
--   Moreover, for every $k\notin\{i,j\}$, one has $(Ww)_k=w_k$ for every vector $w$, and $We_k=e_k$ for the standard basis vector $e_k$. This is a coordinate elimination step toward exact unitary generation.
-- source:
--   Local Lean source: `Solutions/HKOT23TwoLevelElimination.lean`, lines 40–62 (module `Solutions.HKOT23TwoLevelElimination`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

import Definitions.hex_dd.hex_0f.Def_HKOT23Verified_HKOT23TwoLevelElimination
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Logic.Equiv.Fintype
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_21.hex_31.Thm_HKOT23_BHH_exists_givens_rotation
import Theorems.hex_d6.hex_dc.Thm_HKOT23_BHH_twoLevel_mulVec_pair
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.eliminate_one_coordinate {α : Type*} [Fintype α] [DecidableEq α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (i j : α) (hij : i ≠ j) (v : α → ℂ) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧ (W.val*ᵥv) j=0 ∧
      (∀ w k,k ≠ i → k ≠ j → (W.val*ᵥw) k=w k) ∧
      (∀ k,k ≠ i → k ≠ j → W.val*ᵥ(Pi.single k (1:ℂ))=Pi.single k 1) := by sorry
