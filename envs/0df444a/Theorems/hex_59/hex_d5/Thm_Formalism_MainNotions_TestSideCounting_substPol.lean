-- Prove2me | Theorems.hex_59.hex_d5.Thm_Formalism_MainNotions_TestSideCounting_substPol
-- name    : Formalism.MainNotions.TestSideCounting.substPol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:31:50.598964+00:00
-- url     : https://prove2.me/theorems/59d5b56b-29fa-5676-98ca-df4d81762108
-- title:
--   Test Side Counting: subst Pol
-- statement:
--   The Test Side Counting construction uses the subst Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstSPtrue.lean#L216-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstSPtrue.lean#L216-L243

import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.substPol : SubstPol := by sorry
