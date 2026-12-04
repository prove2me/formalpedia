-- Prove2me | Theorems.hex_48.hex_d6.Thm_Formalism_L2_DIV_FunSharpTop_closed_largeE
-- name    : Formalism.L2.DIV.FunSharpTop.closed_largeE
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:11:59.622835+00:00
-- url     : https://prove2.me/theorems/48d6c63d-df49-5574-bf80-d22feccb6e69
-- title:
--   Fun Sharp Top: closed large E
-- statement:
--   The Fun Sharp Top construction uses the closed large E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L43-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L43-L61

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

theorem Formalism.L2.DIV.FunSharpTop.closed_largeE {𝒞 : FamClass} {P Q : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (K0 : ℝ → TransportedAlt) (hP : Closed 𝒞 P)
    (h : ∀ {eps : ℝ} (Fm : FamP eps) (CH : ℝ), Fm.Large (K0 eps) CH → P Fm CH → Q Fm CH) : Closed 𝒞 Q := by sorry
