-- Prove2me | Theorems.hex_81.hex_9e.Thm_Formalism_MainNotions_Gaps_CC_Fib_sum_inv_card_stabilizer
-- name    : Formalism.MainNotions.Gaps.CC.Fib.sum_inv_card_stabilizer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:07:11.409167+00:00
-- url     : https://prove2.me/theorems/819ed008-1c23-53aa-9cea-1a102927417c
-- title:
--   Fib: sum inv card stabilizer
-- statement:
--   The Fib construction uses the sum inv card stabilizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L246-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L246-L265

import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_eb.hex_f5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountFib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Fib
open MulAction
variable {G : Type*} [Group G]

theorem Formalism.MainNotions.Gaps.CC.Fib.sum_inv_card_stabilizer (H X : Type*) [Group H] [MulAction H X] [Finite H] [Finite X]
    [Fintype (orbitRel.Quotient H X)] :
    ∑ ω : orbitRel.Quotient H X, ((Nat.card (stabilizer H (Quotient.out ω)) : ℝ))⁻¹ =
      (Nat.card X : ℝ) / Nat.card H := by sorry
