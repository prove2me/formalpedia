-- Prove2me | Theorems.hex_9d.hex_5c.Thm_GlobalTheory_TenTypes_nfAll_add_left
-- name    : GlobalTheory.TenTypes.nfAll_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:43:46.780147+00:00
-- url     : https://prove2.me/theorems/9d5c0f90-6a36-598d-a7fd-74a5e8e82d67
-- title:
--   Ten Types: nf All add left
-- statement:
--   The Ten Types construction uses the nf All add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TensorTypesRealPlacesEquivSpanWeylModules.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TensorTypesRealPlacesEquivSpanWeylModules.lean#L34-L38

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_83.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearIsometryCompactUnitaryTypeWeylMoStatement
import Definitions.hex_88.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFockFormPureTensorPropertiesStatement
import Definitions.hex_ac.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsConjLinearOfGramEqStatement
import Definitions.hex_50.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TensorTypesRealPlacesEquivSpanWeylModules
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.TenTypes.nfAll_add_left {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (p p' q : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    nfAll lam (p + p') q = nfAll lam p q + nfAll lam p' q := by sorry
