-- Prove2me | Theorems.hex_78.hex_d7.Thm_Formalism_MainNotions_FamP_large_sup
-- name    : Formalism.MainNotions.FamP.large_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:58:02.796781+00:00
-- url     : https://prove2.me/theorems/78d75ca3-13d9-47f2-af42-14b273064147
-- title:
--   Fam P: large sup
-- statement:
--   The Fam P construction uses the large sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L147-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ParamsHeightRankConstant.lean#L147-L155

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

theorem Formalism.MainNotions.FamP.large_sup {eps : ℝ} (Fm : FamP eps) (K K' : TransportedAlt) (CH : ℝ) :
    Fm.Large (K.sup K') CH ↔ Fm.Large K CH ∧ Fm.Large K' CH := by sorry
