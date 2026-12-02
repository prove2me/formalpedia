-- Prove2me | Theorems.hex_4a.hex_79.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthSplit_of_min
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.orthSplit_of_min
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:21:22.960004+00:00
-- url     : https://prove2.me/theorems/4a79d9ee-bbf4-566d-864d-f3131b598045
-- title:
--   Symmetric Form Blocks: orth Split of min
-- statement:
--   The Symmetric Form Blocks construction uses the orth Split of min property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthSplitOfMin.lean#L119-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthSplitOfMin.lean#L119-L120

import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
import Definitions.hex_ea.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthSplitOfMin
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
open MvPolynomial

theorem Formalism.MainNotions.G.SymmetricFormBlocks.orthSplit_of_min (hM : OrthMin) : OrthSplit := by sorry
