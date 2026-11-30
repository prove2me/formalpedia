-- Prove2me | Theorems.hex_ce.hex_f5.Thm_Formalism_MainNotions_FamP_params_Cpde
-- name    : Formalism.MainNotions.FamP.params_Cpde
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:54:42.127816+00:00
-- url     : https://prove2.me/theorems/cef53668-3830-5a9f-ac55-e646679165af
-- title:
--   Fam P: params Cpde
-- statement:
--   The Fam P construction uses the params Cpde property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L75-L76

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
open Formalism.MainNotions.FamP
variable {eps : ℝ} (Fm : FamP eps)

theorem Formalism.MainNotions.FamP.params_Cpde (x : ℝ) (hx : Fm.x1 < x) (i : Fm.Ix x) : (Fm.params x hx i).Cpde = Fm.Cpde := by sorry
