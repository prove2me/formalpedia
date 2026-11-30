-- Prove2me | Theorems.hex_a3.hex_70.Thm_GlobalTheory_TenTypes_factor_eq
-- name    : GlobalTheory.TenTypes.factor_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:57:31.764988+00:00
-- url     : https://prove2.me/theorems/a370c7b3-068c-5407-9e08-8e03b8c53c7e
-- title:
--   Ten Types: factor eq
-- statement:
--   The Ten Types construction uses the factor eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TensorTypesRealPlacesEquivSpanWeylModules.lean#L65-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TensorTypesRealPlacesEquivSpanWeylModules.lean#L65-L85

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_83.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearIsometryCompactUnitaryTypeWeylMoStatement
import Definitions.hex_88.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorPropertiesStatement
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearOfGramEqStatement
import Definitions.hex_50.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TensorTypesRealPlacesEquivSpanWeylModules
import Theorems.hex_7e.hex_d5.Thm_Formalism_LogVandermondeBounds_StandardLattice_factor_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
open GlobalTheory GlobalTheory.TenTypes

theorem GlobalTheory.TenTypes.factor_eq {n : ℕ} (m o a b : Matrix (Fin n) (Fin n) ℂ) (hm : m ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (ho : IsUnit o.det) (s : ℤ) (p : MvPolynomial (Fin n × Fin n) ℂ) (hab : a = o * m * o⁻¹ * b) :
    (o⁻¹ * a).det ^ s * MvPolynomial.eval (fun v : Fin n × Fin n => (o⁻¹ * a) v.1 v.2)
        ((m.det ^ (-s)) • Formalism.GradedWeylDivisibility.rowAct ℂ mᴴ p) =
      (o⁻¹ * b).det ^ s * MvPolynomial.eval (fun v : Fin n × Fin n => (o⁻¹ * b) v.1 v.2) p := by sorry
