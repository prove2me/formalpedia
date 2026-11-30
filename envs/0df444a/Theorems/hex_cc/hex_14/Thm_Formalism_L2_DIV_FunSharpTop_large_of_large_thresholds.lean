-- Prove2me | Theorems.hex_cc.hex_14.Thm_Formalism_L2_DIV_FunSharpTop_large_of_large_thresholds
-- name    : Formalism.L2.DIV.FunSharpTop.large_of_large_thresholds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:12:03.412941+00:00
-- url     : https://prove2.me/theorems/cc14880f-80ad-5146-b2b3-a05932ab5019
-- title:
--   Fun Sharp Top: large of large thresholds
-- statement:
--   The Fun Sharp Top construction uses the large of large thresholds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L16-L29

import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_ce.hex_23.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_SharpFunctions_MidExp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.FunSharpTop
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk

theorem Formalism.L2.DIV.FunSharpTop.large_of_large_thresholds {eps : ℝ} {Fm : FamP eps} {K : TransportedAlt} {CH : ℝ} (h : Fm.Large (sharpThresholdTransform K) CH) :
    Fm.Large K (K.mid Fm.cOut) := by sorry
