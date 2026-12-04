-- Prove2me | Theorems.hex_a8.hex_df.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_symmetric_windows
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_symmetric_windows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:46:48.414799+00:00
-- url     : https://prove2.me/theorems/a8df0651-26aa-59a5-8db6-0ee80c596794
-- title:
--   Symmetric Form Blocks: closed of symmetric windows
-- statement:
--   The Symmetric Form Blocks construction uses the closed of symmetric windows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowLevelDimOnAdmissible.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowLevelDimOnAdmissible.lean#L23-L24

import Definitions.hex_47.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfCoefficientFunction
import Definitions.hex_f4.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestLjjFinProved
import Definitions.hex_56.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowLevelDimOnAdmissible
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_symmetric_windows (D : Formalism.BasicNotions.D7) (hF : RestFunY) (hO : OrthLat) (h : SymmetryWindowLevelDimOnAdmissible D) : IntegralityFromMetricForLargeConstants D := by sorry
