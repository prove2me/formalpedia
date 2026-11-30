-- Prove2me | Theorems.hex_92.hex_81.Thm_UpperTheory_Gal_Mod_spPbEqv
-- name    : UpperTheory.Gal.Mod.spPbEqv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:42.193363+00:00
-- url     : https://prove2.me/theorems/9281b3dc-c48c-5621-a769-643462aa10a9
-- title:
--   Mod: sp Pb Eqv
-- statement:
--   The Mod construction uses the sp Pb Eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSpPbEqv.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PSpPbEqv.lean#L7-L27

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_7f.hex_30.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PSpPbEqv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Mod

theorem UpperTheory.Gal.Mod.spPbEqv : ∀ (R : Type) [CommRing R] (F : Shv R) {W X Y Z : Scheme.{0}} (f : W ⟶ X) (g : W ⟶ Y)
    (h : X ⟶ Z) (k : Y ⟶ Z), IsPullback f g h k → Eqv R (sch.map (pullback.fst h k)) F →
    Eqv R (sch.map f) F := by sorry
