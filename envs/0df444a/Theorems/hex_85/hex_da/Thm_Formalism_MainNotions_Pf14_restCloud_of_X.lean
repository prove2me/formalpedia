-- Prove2me | Theorems.hex_85.hex_da.Thm_Formalism_MainNotions_Pf14_restCloud_of_X
-- name    : Formalism.MainNotions.Pf14.restCloud_of_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:46:09.544509+00:00
-- url     : https://prove2.me/theorems/85daab0a-061f-4964-acc0-76c8586a0c7e
-- title:
--   Pf14: rest Cloud of X
-- statement:
--   The Pf14 construction uses the rest Cloud of X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RestCloudOfX.lean#L71-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/RestCloudOfX.lean#L71-L84

import Definitions.hex_b1.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RemainingWeightVectorCount
import Definitions.hex_36.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RestCloudOfX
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning MvPolynomial

theorem Formalism.MainNotions.Pf14.restCloud_of_X (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ)
    (hX : RestCloudX D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) :
    RestCloud D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 := by sorry
