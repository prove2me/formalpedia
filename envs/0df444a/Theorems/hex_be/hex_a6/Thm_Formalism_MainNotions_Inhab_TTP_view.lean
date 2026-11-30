-- Prove2me | Theorems.hex_be.hex_a6.Thm_Formalism_MainNotions_Inhab_TTP_view
-- name    : Formalism.MainNotions.Inhab.TTP_view
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:08:27.408643+00:00
-- url     : https://prove2.me/theorems/bea609a3-0b5e-4158-bea1-9a1e6d93ac3b
-- title:
--   Inhab: TTP view
-- statement:
--   The Inhab construction uses the TTP view property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L35-L35

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ)

theorem Formalism.MainNotions.Inhab.TTP_view (p : ℕ) : G.TTP X K a b p = GC.TTP (viewX X) K a b p := by sorry
