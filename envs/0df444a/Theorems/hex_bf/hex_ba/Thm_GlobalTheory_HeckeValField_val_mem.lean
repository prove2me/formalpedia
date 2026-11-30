-- Prove2me | Theorems.hex_bf.hex_ba.Thm_GlobalTheory_HeckeValField_val_mem
-- name    : GlobalTheory.HeckeValField.val_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:00.789998+00:00
-- url     : https://prove2.me/theorems/bfbaa44d-d9ee-5557-9ccc-912a9b7d6fc6
-- title:
--   Hecke Val Field: val mem
-- statement:
--   The Hecke Val Field construction uses the val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharacterFiniteIdeleValueMemField.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharacterFiniteIdeleValueMemField.lean#L26-L29

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_51.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorization
import Definitions.hex_30.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeakApproxUnitFinitePlace
import Definitions.hex_b7.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterFiniteIdeleValueMemField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.HeckeValField
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.HeckeValField.val_mem (χ : HChar E) {M : IntermediateField ℚ ℂ} (hM : valueField χ 0 ≤ M)
    {v : HeightOneSpectrum (𝓞 E)} (hv : χ.UnrAt v) : χ.val v ∈ unitsIn M := by sorry
