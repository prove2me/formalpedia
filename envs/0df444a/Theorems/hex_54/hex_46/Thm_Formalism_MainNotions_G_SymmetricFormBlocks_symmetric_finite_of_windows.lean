-- Prove2me | Theorems.hex_54.hex_46.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_symmetric_finite_of_windows
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.symmetric_finite_of_windows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:46:36.009174+00:00
-- url     : https://prove2.me/theorems/54467d3e-32d3-5a50-bfc5-38207980b119
-- title:
--   Symmetric Form Blocks: symmetric finite of windows
-- statement:
--   The Symmetric Form Blocks construction uses the symmetric finite of windows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowLevelDimOnAdmissible.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowLevelDimOnAdmissible.lean#L18-L21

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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.symmetric_finite_of_windows (D : Formalism.BasicNotions.D7) (h : SymmetryWindowLevelDimOnAdmissible D) : SymmetryFinitenessWindowLevelDimOnAdmissible D := by sorry
