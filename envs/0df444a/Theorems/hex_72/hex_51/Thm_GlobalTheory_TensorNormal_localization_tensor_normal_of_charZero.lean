-- Prove2me | Theorems.hex_72.hex_51.Thm_GlobalTheory_TensorNormal_localization_tensor_normal_of_charZero
-- name    : GlobalTheory.TensorNormal.localization_tensor_normal_of_charZero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:41:31.702346+00:00
-- url     : https://prove2.me/theorems/7251bb4e-a9d0-5210-a3ac-9e5d61f65a73
-- title:
--   Tensor Normal: localization tensor normal of char Zero
-- statement:
--   The Tensor Normal construction uses the localization tensor normal of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationTensorNormalOfCharZero.lean#L14-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalizationTensorNormalOfCharZero.lean#L14-L116

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_a3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainIntegrallyClosedOfCompletionStatement
import Definitions.hex_ab.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionNormalOfUnramifiedStatement
import Definitions.hex_c1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNoetherianStatement
import Definitions.hex_7c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationDominatedStatement
import Definitions.hex_26.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorPrimeContractionMaximalStatement
import Definitions.hex_9a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorLocalizationNormalDomainStatement
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationTensorNormalOfCharZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.TensorNormal.localization_tensor_normal_of_charZero : ∀ (A C R : Type) [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A] [CommRing C] [Algebra A C] [Algebra.EssFiniteType A C] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra A R], (∀ (P : Ideal C) [P.IsPrime], IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) ∧ CharZero (Localization.AtPrime P)) → IsEtaleCompletion (algebraMap A R) → ((residue R).comp (algebraMap A R)).FormallyUnramified → ∀ (Q : Ideal (TensorProduct A C R)) [Q.IsPrime], IsDomain (Localization.AtPrime Q) ∧ IsIntegrallyClosed (Localization.AtPrime Q) ∧ IsNoetherianRing (Localization.AtPrime Q) := by sorry
