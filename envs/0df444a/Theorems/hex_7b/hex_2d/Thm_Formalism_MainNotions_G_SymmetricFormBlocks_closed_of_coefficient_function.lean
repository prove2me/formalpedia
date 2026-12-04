-- Prove2me | Theorems.hex_7b.hex_2d.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_coefficient_function
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_coefficient_function
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:54.745925+00:00
-- url     : https://prove2.me/theorems/7b2d56e9-83c1-5557-8316-a8a6308358b1
-- title:
--   Symmetric Form Blocks: closed of coefficient function
-- statement:
--   The Symmetric Form Blocks construction uses the closed of coefficient function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfCoefficientFunction.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfCoefficientFunction.lean#L8-L9

import Definitions.hex_8b.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryFinitenessWindowLevelDimOnAdmissible
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_47.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfCoefficientFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_coefficient_function (D : Formalism.BasicNotions.D7) (hF : RestFunY) (hO : OrthLat) (h : SymmetryFinitenessWindowLevelDimOnAdmissible D) : Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D := by sorry
