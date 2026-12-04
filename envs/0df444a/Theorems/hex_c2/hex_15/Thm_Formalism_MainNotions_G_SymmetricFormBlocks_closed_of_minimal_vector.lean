-- Prove2me | Theorems.hex_c2.hex_15.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_minimal_vector
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_minimal_vector
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T13:04:13.791626+00:00
-- url     : https://prove2.me/theorems/c2154c13-24d4-5875-91e1-7ee5b0f86242
-- title:
--   Symmetric Form Blocks: closed of minimal vector
-- statement:
--   The Symmetric Form Blocks construction uses the closed of minimal vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfMinimalVector.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/ClosedOfMinimalVector.lean#L8-L10

import Definitions.hex_74.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfSplittingMatrix
import Definitions.hex_ea.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthSplitOfMin
import Definitions.hex_ee.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfMinimalVector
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

theorem Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_minimal_vector (D : Formalism.BasicNotions.D7) (hO : OrthMin) (hM : GoodLeSmallMat) (h : RestWinE D) :
    Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D := by sorry
