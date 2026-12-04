-- Prove2me | Theorems.hex_b3.hex_f6.Thm_GlobalTheory_ParahoricLift_hatL_selfDual_gen
-- name    : GlobalTheory.ParahoricLift.hatL_selfDual_gen
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:25:50.650168+00:00
-- url     : https://prove2.me/theorems/b3f6887e-c030-5cf7-8c1f-df595726dbda
-- title:
--   Parahoric Lift: hat L self Dual gen
-- statement:
--   The Parahoric Lift construction uses the hat L self Dual gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L218-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParahoricLevelLiftsExist.lean#L218-L254

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
open GlobalTheory.LevSplit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.ParahoricLift.hatL_selfDual_gen (c : E ≃ₐ[F] E) (σ : E →ₐ[F] E) (hσ : ∀ x, σ x = c x) (J : Matrix (Fin n) (Fin n) E)
    (Λ : Submodule (𝓞 E) (Fin n → E)) (hfg : Λ.FG) (hspan : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (hcc : ∀ x, c (c x) = x) (hG : ∀ a b, c (Jᵀ a b) = Jᵀ b a) (hdet : Jᵀ.det ≠ 0)
    (hL : ∀ v : Fin n → E, (∀ y ∈ Λ, (∑ a, ∑ b, v a * Jᵀ a b * c (y b)) ∈
      (1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E)) ↔ v ∈ Λ)
    (hint : ∀ s ∈ Formalism.L2.Herm.intAf F E, Formalism.UG.sigR σ (Formalism.L2.Herm.Af F) s ∈ Formalism.L2.Herm.intAf F E)
    (hI : ∀ z, z ∈ GlobalTheory.AdLat.hat1 F ((1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E) ↔
      swp F E z ∈ Formalism.L2.Herm.intAf F E) : HatSelfDual σ J Λ := by sorry
