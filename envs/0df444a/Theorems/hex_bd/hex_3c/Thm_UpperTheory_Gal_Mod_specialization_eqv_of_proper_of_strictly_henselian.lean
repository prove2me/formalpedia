-- Prove2me | Theorems.hex_bd.hex_3c.Thm_UpperTheory_Gal_Mod_specialization_eqv_of_proper_of_strictly_henselian
-- name    : UpperTheory.Gal.Mod.specialization_eqv_of_proper_of_strictly_henselian
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:42.228663+00:00
-- url     : https://prove2.me/theorems/bd3c5c05-082b-5b91-804f-db453d1f2fce
-- title:
--   Mod: specialization eqv of proper of strictly henselian
-- statement:
--   The Mod construction uses the specialization eqv of proper of strictly henselian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/SpecializationEqvOfProperOfStrictlyHenselian.lean#L18-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/SpecializationEqvOfProperOfStrictlyHenselian.lean#L18-L53

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_7c.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_SpecializationEqvOfProperOfStrictlyHenselian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC

theorem UpperTheory.Gal.Mod.specialization_eqv_of_proper_of_strictly_henselian :
    GlobalTheory.EtC.E2 → ∀ (q : ℕ) (A : Type) [CommRing A] [IsLocalRing A], SH A → IsUnit (q : A) → ∀ (k : Type) [Field k] (r : A →+* k), Function.Surjective r → ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of A)) [IsProper p] (i : ℤ), Eqv _ (sch.map (pullback.fst p (Spec.map (CommRingCat.ofHom r)))) (tw q i) := by sorry
