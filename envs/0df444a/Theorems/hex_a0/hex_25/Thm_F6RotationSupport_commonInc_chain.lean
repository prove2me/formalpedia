-- Prove2me | Theorems.hex_a0.hex_25.Thm_F6RotationSupport_commonInc_chain
-- name    : F6RotationSupport.commonInc_chain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T10:27:04.735578+00:00
-- url     : https://prove2.me/theorems/a025ce88-5c84-458c-9721-ac03347f8d06
-- title:
--   F6 Rotation Support: common Inc chain
-- statement:
--   Human Lemma 4e: an incomparable pair would use four distinct men among at most three.
--
--   Source: https://github.com/insammael/stable-marriage-f6/blob/2bbce71bd8dedafd31539ed6a7a5cd71b12f50d6/StableMarriageF6/F6RotationSupportCI2.lean#L205-L227
-- source:
--   https://github.com/insammael/stable-marriage-f6/blob/2bbce71bd8dedafd31539ed6a7a5cd71b12f50d6/StableMarriageF6/F6RotationSupportCI2.lean#L205-L227

import Definitions.hex_0d.hex_9d.Def_StableMarriageF6_F6ConvexWindow
import Definitions.hex_cc.hex_cc.Def_StableMarriageF6_F6RotationSupportCI2
set_option autoImplicit true
noncomputable section
open F6RotationSupport
open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable
variable {R M : Type*} [Fintype R] [PartialOrder R] [Fintype M]

theorem F6RotationSupport.commonInc_chain (supp : R → Finset M)
    (H6 : Fintype.card M ≤ 6)
    (HMIN : ∀ rho : R, 2 ≤ (supp rho).card)
    (HSHARE : ∀ rho sigma : R, (supp rho ∩ supp sigma).Nonempty →
      rho ≤ sigma ∨ sigma ≤ rho)
    (HCAP2 : ∀ Q : Finset R, OrderConvex Q →
      (supportUnion supp Q).card ≤ 2 → Q.card ≤ 1)
    {alpha beta : R} (hab : alpha < beta) :
    F6ConvexWindow.Chain (commonInc alpha beta) := by sorry
