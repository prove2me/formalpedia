-- Prove2me | Theorems.hex_7f.hex_ff.Thm_GlobalTheory_NormalDescent_mem_of_forall_mem_prime
-- name    : GlobalTheory.NormalDescent.mem_of_forall_mem_prime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:20:39.631154+00:00
-- url     : https://prove2.me/theorems/7fff2b67-1337-5eca-a32e-909e7599b0d6
-- title:
--   Normal Descent: mem of forall mem prime
-- statement:
--   The Normal Descent construction uses the mem of forall mem prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemBasicOpenOfMemBasicOpenNormCoeff.lean#L135-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMemBasicOpenOfMemBasicOpenNormCoeff.lean#L135-L231

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapNormCoeff
import Definitions.hex_4f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemBasicOpenOfMemBasicOpenNormCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalDescent
open Polynomial TensorProduct
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B]

theorem GlobalTheory.NormalDescent.mem_of_forall_mem_prime (φ : A →+* B) (hφ : φ.Finite) (b : B) (p : Ideal A) [p.IsPrime]
    (h : ∀ Q : Ideal B, Q.IsPrime → Q.comap φ = p → b ∈ Q) (k : ℕ) (hk : 1 ≤ k) (a : A)
    (ha : algebraMap A (FractionRing A) a = (charK φ hφ (FractionRing A) b).reverse.coeff k) : a ∈ p := by sorry
