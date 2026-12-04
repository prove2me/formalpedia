-- Prove2me | Theorems.hex_c8.hex_90.Thm_UpperTheory_frame_extends_from_pullback
-- name    : UpperTheory.frame_extends_from_pullback
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:04:16.826897+00:00
-- url     : https://prove2.me/theorems/c89019af-ac30-50c1-b8b8-00235af13b0b
-- title:
--   Upper Theory: frame extends from pullback
-- statement:
--   The Upper Theory construction uses the frame extends from pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FrameExtendsFromPullback.lean#L7-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/FrameExtendsFromPullback.lean#L7-L39

import Mathlib
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_ef.hex_cf.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameExtendsFromPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.VB
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory.Twist (resM)

theorem UpperTheory.frame_extends_from_pullback :
    ∀ (X Y : Scheme.{0}) (f : Y ⟶ X) (Q : X.Modules) (r : ℕ) (U : X.Opens) (s : Fin r → Γ(Q, U)) (V : Y.Opens)
        (h : V ≤ f ⁻¹ᵁ U) (y : Y), IsVB Q r → y ∈ V → IsFrame (fun k => pullbackSections f Q h (s k)) →
        ∃ (W : X.Opens) (hW : W ≤ U), f y ∈ W ∧ IsFrame fun k => resM Q hW (s k) := by sorry
