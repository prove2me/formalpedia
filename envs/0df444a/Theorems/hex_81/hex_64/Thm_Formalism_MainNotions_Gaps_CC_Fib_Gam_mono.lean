-- Prove2me | Theorems.hex_81.hex_64.Thm_Formalism_MainNotions_Gaps_CC_Fib_Gam_mono
-- name    : Formalism.MainNotions.Gaps.CC.Fib.Gam_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:10:06.623577+00:00
-- url     : https://prove2.me/theorems/8164b519-b146-5509-8e24-c090d71f6bc9
-- title:
--   Fib: Gam mono
-- statement:
--   The Fib construction uses the Gam mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountFib.lean#L32-L32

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

theorem Formalism.MainNotions.Gaps.CC.Fib.Gam_mono {Γ K U : Subgroup G} (h : U ≤ K) (g : G) : Gam Γ U g ≤ Gam Γ K g := by sorry
