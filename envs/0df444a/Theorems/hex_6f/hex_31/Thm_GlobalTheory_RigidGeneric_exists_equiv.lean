-- Prove2me | Theorems.hex_6f.hex_31.Thm_GlobalTheory_RigidGeneric_exists_equiv
-- name    : GlobalTheory.RigidGeneric.exists_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:50:19.997557+00:00
-- url     : https://prove2.me/theorems/6f31f2f4-df0b-59dd-b442-9a398eb0cc62
-- title:
--   Rigid Generic: exists equiv
-- statement:
--   The Rigid Generic construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L21-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L21-L86

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric

theorem GlobalTheory.RigidGeneric.exists_equiv {R K A A' V V' : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [CommRing A] [CommRing A'] (κ : K →+* A) (κ' : K →+* A') (f : V → A) (f' : V' → A')
    (hf : Function.Injective f) (hf' : Function.Injective f')
    (lin : ∀ a b c, ∃ d, f d = f a + κ c * f b) (lin' : ∀ a b c, ∃ d, f' d = f' a + κ' c * f' b)
    (T : V' → V → Prop)
    (hl : ∀ (c : R) a' a b' b, T a' a → T b' b → ∃ d' d, T d' d ∧ f' d' = f' a' + κ' (algebraMap R K c) * f' b' ∧
      f d = f a + κ (algebraMap R K c) * f b)
    (hz : ∀ a' a, T a' a → (f' a' = 0 ↔ f a = 0))
    (he : ∀ a, ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f b = κ (algebraMap R K c) * f a)
    (he' : ∀ a', ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f' b' = κ' (algebraMap R K c) * f' a') :
    ∃ θ : V' ≃ V, (∀ a' a, θ a' = a ↔ ∃ c : R, c ≠ 0 ∧ ∃ b' b, T b' b ∧ f' b' = κ' (algebraMap R K c) * f' a' ∧
        f b = κ (algebraMap R K c) * f a) ∧
      ∀ (c : K) a b d, f' d = f' a + κ' c * f' b → f (θ d) = f (θ a) + κ c * f (θ b) := by sorry
