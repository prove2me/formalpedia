-- Prove2me | Theorems.hex_b9.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_restTSOp_of
-- name    : Formalism.MainNotions.TestSideCounting.restTSOp_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:37.216091+00:00
-- url     : https://prove2.me/theorems/b9b0f64d-64f6-5348-a167-3215f7db438a
-- title:
--   Test Side Counting: rest TSOp of
-- statement:
--   The Test Side Counting construction uses the rest TSOp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/BaseMatrixAlgebra.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/BaseMatrixAlgebra.lean#L74-L83

import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model.TS (fockR)

theorem Formalism.MainNotions.TestSideCounting.restTSOp_of (hX : RestTSX) (hOp : RestOpF) (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) :
    RestTSOp D CLa Ck Crk Cdeg := by sorry
