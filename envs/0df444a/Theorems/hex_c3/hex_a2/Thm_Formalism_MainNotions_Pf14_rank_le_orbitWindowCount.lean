-- Prove2me | Theorems.hex_c3.hex_a2.Thm_Formalism_MainNotions_Pf14_rank_le_orbitWindowCount
-- name    : Formalism.MainNotions.Pf14.rank_le_orbitWindowCount
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:36:22.483138+00:00
-- url     : https://prove2.me/theorems/c3a23341-a333-5f68-9eca-1e220974cb8c
-- title:
--   Pf14: rank le orbit Window Count
-- statement:
--   The Pf14 construction uses the rank le orbit Window Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/GainBoundAt.lean#L14-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/GainBoundAt.lean#L14-L36

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders

theorem Formalism.MainNotions.Pf14.rank_le_orbitWindowCount (r : ℕ) (de h x : ℝ) (hde : 0 < de) : r ≤ orbitWindowCount r de h x := by sorry
