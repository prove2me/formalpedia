-- Prove2me | Theorems.hex_98.hex_7b.Thm_GlobalTheory_PushoutSquare_isPullback_of_forall_isPushout_app
-- name    : GlobalTheory.PushoutSquare.isPullback_of_forall_isPushout_app
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:01:14.4379+00:00
-- url     : https://prove2.me/theorems/987bc08f-0c7f-4739-ad4f-dc07a44a9194
-- title:
--   Pushout Square: is Pullback of forall is Pushout app
-- statement:
--   The Pushout Square construction uses the is Pullback of forall is Pushout app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackOfForallIsPushoutApp.lean#L9-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullbackOfForallIsPushoutApp.lean#L9-L69

import Mathlib
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
import Definitions.hex_16.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackOfForallIsPushoutApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
open GlobalTheory GlobalTheory.PushoutSquare

theorem GlobalTheory.PushoutSquare.isPullback_of_forall_isPushout_app :
    ∀ (X Y S S' : Scheme.{0}) (j : X ⟶ Y) (p : X ⟶ S') (y : Y ⟶ S) (q : S' ⟶ S), IsAffine S → IsAffine S' → IsAffineHom j → j ≫ y = p ≫ q → (∀ V : Y.Opens, IsAffineOpen V → IsPushout (y.appLE ⊤ V (fun _ _ => trivial)) q.appTop (j.app V) (p.appLE ⊤ (j ⁻¹ᵁ V) (fun _ _ => trivial))) → IsPullback j p y q := by sorry
