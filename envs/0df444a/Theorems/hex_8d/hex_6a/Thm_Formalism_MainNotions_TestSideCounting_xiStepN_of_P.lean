-- Prove2me | Theorems.hex_8d.hex_6a.Thm_Formalism_MainNotions_TestSideCounting_xiStepN_of_P
-- name    : Formalism.MainNotions.TestSideCounting.xiStepN_of_P
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:14:10.904431+00:00
-- url     : https://prove2.me/theorems/8d6a5f47-7216-5969-89de-0c507b57baa5
-- title:
--   Test Side Counting: xi Step N of P
-- statement:
--   The Test Side Counting construction uses the xi Step N of P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/XiStepNOfP.lean#L56-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/XiStepNOfP.lean#L56-L95

import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_8b.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_XiStepNOfP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.TestSideCounting.xiStepN_of_P (C CD CLa : ℝ) (hP : XiStepP C CD CLa) : XiStepN C CD CLa := by sorry
