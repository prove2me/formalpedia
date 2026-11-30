-- Prove2me | Theorems.hex_a6.hex_cd.Thm_GlobalTheory_ConsCompare_exists_semilinear_baseChange
-- name    : GlobalTheory.ConsCompare.exists_semilinear_baseChange
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:20:09.66414+00:00
-- url     : https://prove2.me/theorems/a6cd8d94-aece-5433-a19d-cfb958275eb9
-- title:
--   Cons Compare: exists semilinear base Change
-- statement:
--   The Cons Compare construction uses the exists semilinear base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L131-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L131-L199

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare

theorem GlobalTheory.ConsCompare.exists_semilinear_baseChange : ∀ (O B M : Type) [CommRing O] [IsDomain O] [CommRing B] [IsDomain B] [Algebra O B] [AddCommGroup M] [Module O M] (κ : FractionRing O →+* FractionRing B), (∀ a : O, κ (algebraMap O (FractionRing O) a) = algebraMap B (FractionRing B) (algebraMap O B a)) → ∃ ι : (FractionRing O ⊗[O] M) →ₛₗ[κ] (FractionRing B ⊗[B] (B ⊗[O] M)), (∀ S : Set (FractionRing O ⊗[O] M), Submodule.span (FractionRing O) S = ⊤ → Submodule.span (FractionRing B) (ι '' S) = ⊤) ∧ ∀ S : Set (FractionRing O ⊗[O] M), Submodule.span O S = LinearMap.range (TensorProduct.mk O (FractionRing O) M 1) → Submodule.span B (ι '' S) = LinearMap.range (TensorProduct.mk B (FractionRing B) (B ⊗[O] M) 1) := by sorry
