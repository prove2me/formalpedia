-- Prove2me | Theorems.hex_da.hex_50.Thm_Formalism_MainNotions_Gaps_CC_Fib_stabilizer_eq_bot
-- name    : Formalism.MainNotions.Gaps.CC.Fib.stabilizer_eq_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:14:17.596251+00:00
-- url     : https://prove2.me/theorems/da50a4d9-0f2a-5b60-ab8f-2a3c081ed3f2
-- title:
--   Fib: stabilizer eq bot
-- statement:
--   The Fib construction uses the stabilizer eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L235-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L235-L244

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

theorem Formalism.MainNotions.Gaps.CC.Fib.stabilizer_eq_bot {Γ K U : Subgroup G} (hUK : U ≤ K) (g : G)
    (htriv : ∀ k : K, Gam Γ U (g * k) = ⊥) (y : K ⧸ U.subgroupOf K) :
    stabilizer (Gam Γ K g) y = ⊥ := by sorry
