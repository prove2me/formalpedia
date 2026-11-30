-- Prove2me | Theorems.hex_8e.hex_ec.Thm_GlobalTheory_AdelicU_SelfDual_forall_isSelfDualAt_iff
-- name    : GlobalTheory.AdelicU.SelfDual.forall_isSelfDualAt_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:51:27.544083+00:00
-- url     : https://prove2.me/theorems/8eecab55-a06f-5f42-9153-a5c076e13ba2
-- title:
--   Self Dual: forall is Self Dual At iff
-- statement:
--   The Self Dual construction uses the forall is Self Dual At iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L350-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L350-L354

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU GlobalTheory.AdelicU.SelfDual
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J} {L L' : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.AdelicU.SelfDual.forall_isSelfDualAt_iff (hJ : J.det ≠ 0) (hL : Submodule.IsLattice E L) :
    (∀ v, IsSelfDualAt σ J L v) ↔ ∀ y : Fin n → E, (y ∈ L ↔ ∀ x ∈ L, hE σ J x y ∈ (algebraMap (𝓞 E) E).range) := by sorry
