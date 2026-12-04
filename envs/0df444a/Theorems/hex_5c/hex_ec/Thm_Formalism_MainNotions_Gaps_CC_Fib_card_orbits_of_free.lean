-- Prove2me | Theorems.hex_5c.hex_ec.Thm_Formalism_MainNotions_Gaps_CC_Fib_card_orbits_of_free
-- name    : Formalism.MainNotions.Gaps.CC.Fib.card_orbits_of_free
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:19.335056+00:00
-- url     : https://prove2.me/theorems/5cec7b95-b6d1-5926-85c4-9b62d32774c7
-- title:
--   Fib: card orbits of free
-- statement:
--   The Fib construction uses the card orbits of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L267-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L267-L275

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

theorem Formalism.MainNotions.Gaps.CC.Fib.card_orbits_of_free (H X : Type*) [Group H] [MulAction H X] [Finite H] [Finite X]
    (hfree : ∀ x : X, stabilizer H x = ⊥) :
    (Nat.card (orbitRel.Quotient H X) : ℝ) = (Nat.card X : ℝ) / Nat.card H := by sorry
