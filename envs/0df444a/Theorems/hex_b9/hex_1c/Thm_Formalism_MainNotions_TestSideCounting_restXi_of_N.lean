-- Prove2me | Theorems.hex_b9.hex_1c.Thm_Formalism_MainNotions_TestSideCounting_restXi_of_N
-- name    : Formalism.MainNotions.TestSideCounting.restXi_of_N
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:03:48.101489+00:00
-- url     : https://prove2.me/theorems/b91cc875-3a6c-589b-9758-0fb242b29c47
-- title:
--   Test Side Counting: rest Xi of N
-- statement:
--   The Test Side Counting construction uses the rest Xi of N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestNDOfAdm.lean#L82-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestNDOfAdm.lean#L82-L84

import Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
import Definitions.hex_8e.hex_2f.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestNDOfAdm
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

theorem Formalism.MainNotions.TestSideCounting.restXi_of_N (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CH CE C6 C18 : ℝ)
    (hN : RestXiN D CLa Ck Crk Cdeg CH CE C6 C18) : RestXi D CLa Ck Crk Cdeg CH CE C6 C18 := by sorry
