-- Prove2me | Theorems.hex_d2.hex_e9.Thm_HKOT23_BHH_phase_on_coordinate
-- name    : HKOT23.BHH.phase_on_coordinate
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:18:26.768266+00:00
-- url     : https://prove2.me/theorems/d2e93e9c-9373-5e2a-bd4a-82ceffaf9a2c
-- title:
--   A two-level-generated subgroup contains every coordinate phase
-- statement:
--   Let $\alpha$ be a finite index set with at least two elements, and let $K\le\mathrm U(\mathbb C^\alpha)$ satisfy $\mathrm{HasTwoLevelRotations}$. For any $i\in\alpha$ and $c\in\mathbb C$ with $c\overline c=1$, there exists $W\in K$ whose matrix is
--   $$W=\operatorname{diag}(d_k),\qquad d_k=\begin{cases}c,&k=i,\\1,&k\ne i.\end{cases}$$
--
--   This provides the remaining phase correction in exact unitary generation by two-level operations.
-- source:
--   Local Lean source: `Solutions/HKOT23TwoLevelPhases.lean`, lines 9–46 (module `Solutions.HKOT23TwoLevelPhases`). Circuit-construction support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2), using the exact controlled-gate and local-gate methods of Barenco et al. (https://arxiv.org/abs/quant-ph/9503016).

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
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.phase_on_coordinate {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (K : Subgroup (Matrix.unitaryGroup α ℂ)) (hK : HKOT23.BHH.HasTwoLevelRotations K)
    (i : α) (c : ℂ) (hc : c*star c=1) :
    ∃ W : Matrix.unitaryGroup α ℂ,W ∈ K ∧
      W.val=Matrix.diagonal (fun k => if k=i then c else 1) := by sorry
