-- Prove2me | Theorems.hex_c1.hex_74.Thm_Formalism_L2_DIV_FunSharpTop_closed_atMid
-- name    : Formalism.L2.DIV.FunSharpTop.closed_atMid
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:51:04.491545+00:00
-- url     : https://prove2.me/theorems/c174d4dd-cae5-5f98-8ab1-77e0a4cd933a
-- title:
--   Fun Sharp Top: closed at Mid
-- statement:
--   The Fun Sharp Top construction uses the closed at Mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L31-L41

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

theorem Formalism.L2.DIV.FunSharpTop.closed_atMid {𝒞 : FamClass} {P : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (h : Closed 𝒞 P) :
    ∃ f : ℝ → List ℝ → ℝ, Closed 𝒞 fun {eps} Fm _ => P Fm (f eps Fm.cOut) := by sorry
