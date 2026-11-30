-- Prove2me | Theorems.hex_7e.hex_e0.Thm_Formalism_MainNotions_TestSideCounting_restGeomU
-- name    : Formalism.MainNotions.TestSideCounting.restGeomU
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:59:39.300006+00:00
-- url     : https://prove2.me/theorems/7ee0326f-f6df-5476-906d-86b1948fbd4d
-- title:
--   Test Side Counting: rest Geom U
-- statement:
--   The Test Side Counting construction uses the rest Geom U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4OfAdmittedTheoremII.lean#L64-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OneSidedLemma4OfAdmittedTheoremII.lean#L64-L148

import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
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
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.TestSideCounting.restGeomU : RestGeomU := by sorry
