-- Prove2me | Theorems.hex_89.hex_36.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_MT_of_marked
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_MT_of_marked
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:54:50.225674+00:00
-- url     : https://prove2.me/theorems/893619dd-3d13-5335-b91c-e7da395c1eb1
-- title:
--   Witt Frame Localiser Orders: bf MT of marked
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf MT of marked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2705-L2776
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2705-L2776

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n']

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_MT_of_marked (TT : Finset (Fin n')) (r u : ℕ) (hn : Even n') (s : ℕ) (hs : s < n' / ((6 * r + 1) * u))
    (hM : Formalism.G0.Marked (TT.map Fin.valEmbedding) r u s) (q : ℤ) :
    bf_MT TT r u ((n' : ℤ) * q + (s : ℤ) * (((6 * r + 1 : ℕ) : ℤ) * u)) := by sorry
