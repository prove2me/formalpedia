-- Prove2me | Theorems.hex_6b.hex_37.Thm_Formalism_L2_SG_AllRowsOf_ES_cyl_coeff_zero
-- name    : Formalism.L2.SG.AllRowsOf.ES_cyl_coeff_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:48:42.219393+00:00
-- url     : https://prove2.me/theorems/6b37349f-5598-596f-9c4a-076f743b1d46
-- title:
--   All Rows Of: ES cyl coeff zero
-- statement:
--   The All Rows Of construction uses the ES cyl coeff zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L962-L1000
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/AllRowsOf.lean#L962-L1000

import Mathlib
import Definitions.hex_17.hex_f6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowDict
import Definitions.hex_e7.hex_c6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RowDictPf
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
import Definitions.hex_1d.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BunExists
import Definitions.hex_af.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUniUpMul
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Polynomial Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict
open scoped InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.AllRowsOf
open Matrix
open scoped TensorProduct
open Formalism.L2.SG.Pf.unitaryCongruence Formalism.L2.SG.Pf.RowDictPf
attribute [local instance] Formalism.L2.SG.AllRowsOf.factG''
attribute [local instance] Formalism.L2.SG.AllRowsOf.neZeroG''
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.AllRowsOf.ES_cyl_coeff_zero (k : Fin 2) (S : Set (Tup D k)) (γ : G0g D.nd) (kv0 : Σ k : Fin 2, D.nd.PlG k)
    (hk : kv0.1 ≠ k) (hγ : γ kv0 ≠ 1) : (ES (D := D) (cyl D k (S : Set (Tup D k)))).coeff γ = 0 := by sorry
