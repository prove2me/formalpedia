-- Prove2me | Theorems.hex_88.hex_7b.Thm_Formalism_MainNotions_TestSideCounting_restXiN_of_P
-- name    : Formalism.MainNotions.TestSideCounting.restXiN_of_P
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T02:14:12.564734+00:00
-- url     : https://prove2.me/theorems/887b64f8-1f7f-555e-89ad-3a6be85117e6
-- title:
--   Test Side Counting: rest Xi N of P
-- statement:
--   The Test Side Counting construction uses the rest Xi N of P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/XiStepNOfP.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/XiStepNOfP.lean#L97-L101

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

theorem Formalism.MainNotions.TestSideCounting.restXiN_of_P (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CH CE C6 C18 : ℝ)
    (hP : RestXiP D CLa Ck Crk Cdeg CH CE C6 C18) : RestXiN D CLa Ck Crk Cdeg CH CE C6 C18 := by sorry
