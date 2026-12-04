-- Prove2me | Theorems.hex_69.hex_1b.Thm_PositivityTheory_ThKF_Unit_atL_eq
-- name    : PositivityTheory.ThKF.Unit.atL_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:20:47.223917+00:00
-- url     : https://prove2.me/theorems/691b7f40-4d1f-5ac2-8e55-41756fa06358
-- title:
--   Unit: at L eq
-- statement:
--   The Unit construction uses the at L eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/FockSecondActionMatrixUnitEq.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/FockSecondActionMatrixUnitEq.lean#L81-L81

import Definitions.hex_e2.hex_1d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsGreatestProperInvariantSubmoduleOfSide
import Definitions.hex_d8.hex_4c.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensMax
import Definitions.hex_9d.hex_73.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_UnitDef
import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
import Definitions.hex_1c.hex_07.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLParity
import Definitions.hex_3c.hex_16.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_FockSecondActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Unit
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.ThK PiTensorProduct
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.ThKF.Unit.atL_eq (w : ι) (L : Module.End ℂ V) : atL w L = atPl (V := fun _ => V) w L := by sorry
