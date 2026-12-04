-- Prove2me | Theorems.hex_b4.hex_4a.Thm_GlobalTheory_AmplitudeConst_prod_finrank_loc
-- name    : GlobalTheory.AmplitudeConst.prod_finrank_loc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:39:19.761019+00:00
-- url     : https://prove2.me/theorems/b44a55a0-ece9-540f-b5c4-0b2e59302adb
-- title:
--   Amplitude Const: prod finrank loc
-- statement:
--   The Amplitude Const construction uses the prod finrank loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeConstantEqProdCovolumes.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeConstantEqProdCovolumes.lean#L36-L39

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_d0.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormalizingConstantEq
import Definitions.hex_18.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductL2PositiveStatement
import Definitions.hex_f7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeConstantEqProdCovolumes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AmplitudeConst

theorem GlobalTheory.AmplitudeConst.prod_finrank_loc {D : D7} (X : HidaSetting D) (u : D.what₂.Word) :
    ∏ τ : D.what₂.Tau, (Module.finrank ℂ (X.Vloc u (vOf X τ)) : ℝ) = (Module.finrank ℂ (X.Vpi u) : ℝ) := by sorry
