-- Prove2me | Theorems.hex_b0.hex_f1.Thm_UpperTheory_V_X_Kato_bkMap
-- name    : UpperTheory.V.X.Kato.bkMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T18:47:07.464542+00:00
-- url     : https://prove2.me/theorems/b0f18c0a-11dc-5e7d-b783-bed212c97f32
-- title:
--   Kato: bk Map
-- statement:
--   The Kato construction uses the bk Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoBkMap.lean#L6-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/KatoBkMap.lean#L6-L29

import Mathlib
import Definitions.hex_ad.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_QuotRepMk
import Definitions.hex_45.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoBkMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published.Kato

theorem UpperTheory.V.X.Kato.bkMap :
    ∀ (l : ℕ) [Fact l.Prime] (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] (C V : Type) [CommRing C] [Algebra ℚ_[l] C] [AddCommGroup V] [Module C V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] C V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousConstSMul C V] (C' V' : Type) [CommRing C'] [Algebra ℚ_[l] C'] [AddCommGroup V'] [Module C' V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] C' V'] [TopologicalSpace V'] [IsTopologicalAddGroup V'] [ContinuousConstSMul C' V'] (ρ : Representation C (G F Ω) V) (ρ' : Representation C' (G F Ω) V') (f : V →ₗ[ℚ_[l]] V'), (∀ g x, f (ρ g x) = ρ' g (f x)) → ∀ c : G F Ω → V, Continuous (fun g => f (c g)) → IsBK l ρ c → IsBK l ρ' (fun g => f (c g)) := by sorry
