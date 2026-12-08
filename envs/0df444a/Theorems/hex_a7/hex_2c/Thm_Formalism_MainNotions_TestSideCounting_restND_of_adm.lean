-- Prove2me | Theorems.hex_a7.hex_2c.Thm_Formalism_MainNotions_TestSideCounting_restND_of_adm
-- name    : Formalism.MainNotions.TestSideCounting.restND_of_adm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:05:03.287471+00:00
-- url     : https://prove2.me/theorems/a72cbb6b-7801-5ec5-be13-383ed9baf801
-- title:
--   Test Side Counting: rest ND of adm
-- statement:
--   The Test Side Counting construction uses the rest ND of adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestNDOfAdm.lean#L14-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestNDOfAdm.lean#L14-L80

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
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.TestSideCounting.restND_of_adm (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hA : tableLineDegreeFive.admitted D CLa Ck Crk Cdeg) : RestND CLa := by sorry
