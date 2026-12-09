-- Prove2me | Theorems.hex_88.hex_44.Thm_PositivityTheory_Rg_BcB_E2_duality_diagonalClass_of_affineProperBaseChange
-- name    : PositivityTheory.Rg.BcB.E2.duality_diagonalClass_of_affineProperBaseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:41:42.325953+00:00
-- url     : https://prove2.me/theorems/8844e32a-fd24-5fb0-a1db-cd382ad7fdb0
-- title:
--   E2: duality diagonal Class of affine Proper Base Change
-- statement:
--   The E2 construction uses the duality diagonal Class of affine Proper Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/DualityDiagonalClassOfAffineProperBaseChange.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/DualityDiagonalClassOfAffineProperBaseChange.lean#L47-L57

import Definitions.hex_8e.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OneStepOf
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3e.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_DualityDiagonalClassOfAffineProperBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped ENNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH

theorem PositivityTheory.Rg.BcB.E2.duality_diagonalClass_of_affineProperBaseChange (h : OrthogonalKeepingOperator) : E.E2 := by sorry
