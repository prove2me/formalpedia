-- Prove2me | Theorems.hex_c4.hex_1b.Thm_GlobalTheory_SelmerLevel_fracClasses_eq
-- name    : GlobalTheory.SelmerLevel.fracClasses_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:45:26.026346+00:00
-- url     : https://prove2.me/theorems/c41b0f4a-8484-5242-8fc9-1aafaf9ed13b
-- title:
--   Selmer Level: frac Classes eq
-- statement:
--   The Selmer Level construction uses the frac Classes eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L298-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CompatibleCoboundaries.lean#L298-L348

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O']
  [FaithfulSMul O O'] [Module.Finite O O'] {ι : Type} [Fintype ι] (b : Module.Basis ι O O')
attribute [local instance] FractionRing.liftAlgebra
open Formalism.MainNotions.BlochKatoReduction

theorem GlobalTheory.SelmerLevel.fracClasses_eq {Γ O₀ : Type} [Group Γ] [TopologicalSpace Γ] [CommRing O₀] (φ : O₀ →+* O)
    (hφ : Function.Injective φ) {r : ℕ} (ρ : Representation O Γ (Fin r → KmodO O))
    (ρ' : Representation O' Γ (Fin r → KmodO O'))
    (he : ∀ a g m, (divComp b r).p a (ρ' g m) = ρ g ((divComp b r).p a m))
    (hu : ∃ a, IsUnit (b.repr 1 a)) {C : Type}
    (P : C → Prop) (Fr : C → Γ → Fin r → O₀ → O₀ → Prop) (hFr : ∀ c g a n d, Fr c g a n d → d ≠ 0) :
    fracClasses ((algebraMap O O').comp φ) ρ' P Fr =
      ((divComp b r).h1 he).inc '' fracClasses φ ρ P Fr := by sorry
