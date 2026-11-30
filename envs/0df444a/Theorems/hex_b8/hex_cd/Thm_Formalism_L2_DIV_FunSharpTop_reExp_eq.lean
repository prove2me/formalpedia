-- Prove2me | Theorems.hex_b8.hex_cd.Thm_Formalism_L2_DIV_FunSharpTop_reExp_eq
-- name    : Formalism.L2.DIV.FunSharpTop.reExp_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:53:58.23213+00:00
-- url     : https://prove2.me/theorems/b8cd171d-d767-4aa3-b557-f7322b39a31e
-- title:
--   Fun Sharp Top: re Exp eq
-- statement:
--   The Fun Sharp Top construction uses the re Exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityRemainder/SharpFunctions/MidExp.lean#L11-L12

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

theorem Formalism.L2.DIV.FunSharpTop.reExp_eq {eps : ℝ} (Fm : FamP eps) (f : List ℝ → ℝ) (CH : ℝ) :
    reExp f (Fm.cOut ++ Fm.cMid CH) = Fm.cOut ++ Fm.cMid (f Fm.cOut) := by sorry
