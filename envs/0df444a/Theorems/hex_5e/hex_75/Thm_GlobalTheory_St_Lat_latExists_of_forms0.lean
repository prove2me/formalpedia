-- Prove2me | Theorems.hex_5e.hex_75.Thm_GlobalTheory_St_Lat_latExists_of_forms0
-- name    : GlobalTheory.St.Lat.latExists_of_forms0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:33:54.166148+00:00
-- url     : https://prove2.me/theorems/5e75139a-dd3c-4a36-ba33-ca522f553a88
-- title:
--   Lat: lat Exists of forms0
-- statement:
--   The Lat construction uses the lat Exists of forms0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatExistsOfForms0.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatExistsOfForms0.lean#L13-L18

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_08.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LatExistsOfSteps
import Definitions.hex_f7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimitiveVectorNormNegHyperbolicPairStatement
import Definitions.hex_dd.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsotropicOrthHyp
import Definitions.hex_6d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnramifiedDegreeOneOfNcardPlacesOver
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatExistsOfForms0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory GlobalTheory.St GlobalTheory.St.Lat

theorem GlobalTheory.St.Lat.latExists_of_forms0 : ∀ D : D7, Formalism.L2.Forms.Forms0 D D.u₀ → LatExists D := by sorry
