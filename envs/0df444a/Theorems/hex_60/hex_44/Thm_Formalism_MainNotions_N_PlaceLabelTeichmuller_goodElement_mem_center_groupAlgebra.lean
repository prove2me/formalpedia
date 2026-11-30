-- Prove2me | Theorems.hex_60.hex_44.Thm_Formalism_MainNotions_N_PlaceLabelTeichmuller_goodElement_mem_center_groupAlgebra
-- name    : Formalism.MainNotions.N.PlaceLabelTeichmuller.goodElement_mem_center_groupAlgebra
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:31:53.470458+00:00
-- url     : https://prove2.me/theorems/6044f24f-67cd-52da-965b-57d1c3221b20
-- title:
--   Place Label Teichmuller: good Element mem center group Algebra
-- statement:
--   The Place Label Teichmuller construction uses the good Element mem center group Algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L493-L496
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PlaceLabelTeichmuller.lean#L493-L496

import Mathlib
import Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f8.hex_13.Def_Formalism_PadicSubsetSums_StableGradedCounts_FixedByAutomorphismInField
import Definitions.hex_d8.hex_14.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRGoodDualStable
import Definitions.hex_83.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_PlaceLabelTeichmuller
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.PlaceLabelTeichmuller
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Polynomial
variable (D : D7)
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.factG'
attribute [local instance] Formalism.MainNotions.N.PlaceLabelTeichmuller.neZeroG'

theorem Formalism.MainNotions.N.PlaceLabelTeichmuller.goodElement_mem_center_groupAlgebra (a : MonoidAlgebra ℂ (G0g D.nd)) : D.ntypes.e0 * a = a * D.ntypes.e0 := by sorry
