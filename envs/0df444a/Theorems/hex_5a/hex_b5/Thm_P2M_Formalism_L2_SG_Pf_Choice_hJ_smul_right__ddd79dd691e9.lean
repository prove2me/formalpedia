-- Prove2me | Theorems.hex_5a.hex_b5.Thm_P2M_Formalism_L2_SG_Pf_Choice_hJ_smul_right__ddd79dd691e9
-- name    : P2M_Formalism_L2_SG_Pf_Choice_hJ_smul_right__ddd79dd691e9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:29:01.403755+00:00
-- url     : https://prove2.me/theorems/5ab52469-9fbb-57e5-affc-755782fd237e
-- title:
--   P2 M Formalism L2 SG Pf Choice h J smul right  ddd79dd691e9: P2 M Formalism L2 SG Pf Choice h J smul right  ddd79dd691e9
-- statement:
--   The P2 M Formalism L2 SG Pf Choice h J smul right  ddd79dd691e9 construction uses the P2 M Formalism L2 SG Pf Choice h J smul right  ddd79dd691e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean#L228-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/Choice.lean#L228-L229

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Choice
variable {k r : ℕ}
open Formalism.L2.SG.HidaSetting

theorem P2M_Formalism_L2_SG_Pf_Choice_hJ_smul_right__ddd79dd691e9 {n : ℕ} (ε : Fin n → Bool) (c : ℂ) (x y : Fin n → ℂ) : hJ ε x (c • y) = c * hJ ε x y := by sorry

alias «Formalism».«L2».«SG».«Pf».«Choice».«hJ_smul_right'» := P2M_Formalism_L2_SG_Pf_Choice_hJ_smul_right__ddd79dd691e9
