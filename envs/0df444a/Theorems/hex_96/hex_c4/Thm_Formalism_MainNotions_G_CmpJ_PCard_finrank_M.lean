-- Prove2me | Theorems.hex_96.hex_c4.Thm_Formalism_MainNotions_G_CmpJ_PCard_finrank_M
-- name    : Formalism.MainNotions.G.CmpJ.PCard.finrank_M
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:06:58.375265+00:00
-- url     : https://prove2.me/theorems/96c44b8a-d73c-5204-8a0d-9131c9adf8e3
-- title:
--   PCard: finrank M
-- statement:
--   The PCard construction uses the finrank M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypCard.lean#L51-L56

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {p : ℕ} (G : GAtP p)

theorem Formalism.MainNotions.G.CmpJ.PCard.finrank_M [IsFractionRing G.O G.Kf] (hf : ∀ a, Module.Finite G.O ((G.lev a).funMod G.P.HtupW)) :
    finrank G.O G.M = ∑ a, finrank G.O ((G.lev a).funMod G.P.HtupW) := by sorry
