-- Prove2me | Theorems.hex_83.hex_35.Thm_GlobalTheory_AffBaseChange_isPushout_appLE_of_isPullback_of_isAffine
-- name    : GlobalTheory.AffBaseChange.isPushout_appLE_of_isPullback_of_isAffine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:06.873228+00:00
-- url     : https://prove2.me/theorems/833563f7-bd25-5496-ab68-0ddfc1a08d89
-- title:
--   Aff Base Change: is Pushout app LE of is Pullback of is Affine
-- statement:
--   The Aff Base Change construction uses the is Pushout app LE of is Pullback of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutAppLEOfIsPullbackOfIsAffine.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutAppLEOfIsPullbackOfIsAffine.lean#L10-L19

import Mathlib
import Definitions.hex_7b.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_Affine
import Definitions.hex_11.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutAppLEOfIsPullbackOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option autoImplicit false
open GlobalTheory GlobalTheory.AffBaseChange

theorem GlobalTheory.AffBaseChange.isPushout_appLE_of_isPullback_of_isAffine :
    ∀ (X X' S S' : Scheme.{0}) (f : X' ⟶ X) (g : X' ⟶ S') (p : X ⟶ S) (q : S' ⟶ S),
      IsPullback f g p q → IsAffine S → IsAffine S' → ∀ (W : X.Opens), IsAffineOpen W →
      IsPushout (p.appLE ⊤ W (fun _ _ => trivial)) q.appTop (f.app W)
        (g.appLE ⊤ (f ⁻¹ᵁ W) (fun _ _ => trivial)) := by sorry
