-- Prove2me | Theorems.hex_78.hex_e6.Thm_GlobalTheory_AdelicU_SelfDual_hform_eq_sum
-- name    : GlobalTheory.AdelicU.SelfDual.hform_eq_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:52:33.216269+00:00
-- url     : https://prove2.me/theorems/78e63f3f-2363-513e-99ac-e5469d6e9918
-- title:
--   Self Dual: hform eq sum
-- statement:
--   The Self Dual construction uses the hform eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L178-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDualFamilyOfIsLattice.lean#L178-L189

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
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
omit [NumberField E]
variable {L : Submodule (𝓞 E) (Fin n → E)} {k : ℕ} {S : Matrix (Fin n) (Fin k) E} {Φ : Matrix (Fin k) (Fin n) E}

theorem GlobalTheory.AdelicU.SelfDual.hform_eq_sum {A : Type} [CommRing A] (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A)
    {S : Matrix (Fin n) (Fin k) A} {Φ : Matrix (Fin k) (Fin n) A} (h1 : S * Φ = 1) (x y : Fin n → A) :
    hform σ J x y = ∑ j, σ ((Φ *ᵥ x) j) * (((S.map σ)ᵀ * J) *ᵥ y) j := by sorry
