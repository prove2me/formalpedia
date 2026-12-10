-- Prove2me | Theorems.hex_87.hex_52.Thm_PositivityTheory_Rg_BcB_E2_measurable_wt
-- name    : PositivityTheory.Rg.BcB.E2.measurable_wt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:40:19.200136+00:00
-- url     : https://prove2.me/theorems/8752ab21-1873-5f42-bb10-63b930a4ed0d
-- title:
--   E2: measurable wt
-- statement:
--   The E2 construction uses the measurable wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/DualityDiagonalClassOfAffineProperBaseChange.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/EigenvalueSeparation/AlmostEverywhereEigen/DualityDiagonalClassOfAffineProperBaseChange.lean#L14-L17

import Definitions.hex_8e.hex_88.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OneStepOf
import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_3e.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_DualityDiagonalClassOfAffineProperBaseChange
import Theorems.hex_84.hex_bb.Thm_GlobalTheory_GLFirstColumn_measurable_wt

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

theorem PositivityTheory.Rg.BcB.E2.measurable_wt {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} : Measurable (wt : H E a b → ℝ) := by sorry
