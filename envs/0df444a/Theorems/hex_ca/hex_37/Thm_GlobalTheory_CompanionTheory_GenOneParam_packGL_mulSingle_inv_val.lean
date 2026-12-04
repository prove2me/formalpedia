-- Prove2me | Theorems.hex_ca.hex_37.Thm_GlobalTheory_CompanionTheory_GenOneParam_packGL_mulSingle_inv_val
-- name    : GlobalTheory.CompanionTheory.GenOneParam.packGL_mulSingle_inv_val
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:44:09.501594+00:00
-- url     : https://prove2.me/theorems/ca37d72b-a5fc-5a11-910f-b28165ebe255
-- title:
--   Gen One Param: pack GL mul Single inv val
-- statement:
--   The Gen One Param construction uses the pack GL mul Single inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubgroupOneParameterClosedEqTop.lean#L58-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SubgroupOneParameterClosedEqTop.lean#L58-L63

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_42.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubgroupOneParameterClosedEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GenOneParam
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.CompanionTheory.GenOneParam.packGL_mulSingle_inv_val (w w' : ι) (g : GL n ℂ) (i j : n) :
    (packGL (Pi.mulSingle w g))⁻¹.val i j w' =
      if w' = w then g⁻¹.val i j else (1 : Matrix n n ℂ) i j := by sorry
