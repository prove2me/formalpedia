-- Prove2me | Theorems.hex_ac.hex_8a.Thm_Formalism_L2_Pj_recPJ_pt_nonempty
-- name    : Formalism.L2.Pj.recPJ_pt_nonempty
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:45:21.715841+00:00
-- url     : https://prove2.me/theorems/ac8a36f6-309a-5533-898e-9f520d4f6eaf
-- title:
--   Pj: rec PJ pt nonempty
-- statement:
--   The Pj construction uses the rec PJ pt nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecPJThAllNeBot.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RecPJThAllNeBot.lean#L49-L53

import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
variable {D : D7}
variable (T : Top D)
variable {T} (h : LawsP T)

theorem Formalism.L2.Pj.recPJ_pt_nonempty (j : ℕ) (hj : InR D j) (la : HeightOneSpectrum (𝓞 T.Q.c.F)) :
    Nonempty ((recPJ h j hj).Pt la) := by sorry
