-- Prove2me | Theorems.hex_9d.hex_15.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_goodLeSmall_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.goodLeSmall_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:27.794008+00:00
-- url     : https://prove2.me/theorems/9d153fb0-55eb-5af6-a4b3-4c02b2ae6bfb
-- title:
--   Symmetric Form Blocks: good Le Small of
-- statement:
--   The Symmetric Form Blocks construction uses the good Le Small of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodLeSmallMat.lean#L29-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/GoodLeSmallMat.lean#L29-L56

import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_fc.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodCountMem
import Definitions.hex_1e.hex_97.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_GoodLeSmallMat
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
open MvPolynomial Finset

theorem Formalism.MainNotions.G.SymmetricFormBlocks.goodLeSmall_of (h : GoodLeSmallMat) : GoodLeSmall := by sorry
