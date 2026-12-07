-- Prove2me | Theorems.hex_cd.hex_e9.Thm_GlobalTheory_LoopVol_hhz_dcrel
-- name    : GlobalTheory.LoopVol.hhz_dcrel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:19:29.044107+00:00
-- url     : https://prove2.me/theorems/cde9574b-20e2-5180-b8fb-bad9dfcdb15f
-- title:
--   Loop Vol: hhz dcrel
-- statement:
--   The Loop Vol construction uses the hhz dcrel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserCovolumeRelevantTermLeHeightPow.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StabiliserCovolumeRelevantTermLeHeightPow.lean#L16-L22

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_e5.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeIntegralUnipotentStabilizerOfTermStatement
import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_89.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeLeRootCoordinateCoverStatement
import Definitions.hex_eb.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeadMinorGramMatrixConstDoubleCosetStatement
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabiliserCovolumeRelevantTermLeHeightPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LoopVol
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.LoopVol.hhz_dcrel {D : D7} (Λ : Submodule (NumberField.RingOfIntegers D.host.E) (VS D).V) {T T' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F₁ F₂ : LFlag (VS D) D.R.rS T') (h : Formalism.L2.SG.TermDef.DCRel Λ F F₁ F₂) (b C : ℝ) :
    Formalism.MainNotions.S.Cnt.HHZ D b C (ZhatL F F₂) = Formalism.MainNotions.S.Cnt.HHZ D b C (ZhatL F F₁) := by sorry
