-- Prove2me | Theorems.hex_b0.hex_fc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_count_real
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_count_real
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:54:40.43339+00:00
-- url     : https://prove2.me/theorems/b0fc3aeb-4f70-5188-a09b-7c0367d2dced
-- title:
--   Witt Frame Localiser Orders: bd count real
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd count real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1982-L2035
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1982-L2035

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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_count_real (n N G N1 u M P de h lx R B : ℝ)
    (hR : 13 ≤ R) (hh : 0 ≤ h) (hde : 0 < de) (hlx : 1 ≤ lx) (hP0 : 0 < P) (hP1 : P ≤ 1)
    (hud1 : 1 ≤ u * de) (hud2 : u * de ≤ 2) (hM1 : (h + 3) * lx / P ≤ M) (hM2 : M ≤ (h + 3) * lx / P + 1)
    (hG : G = (M + 5) * (R * u)) (hB : B ≤ 2 * ((h + 3) * lx))
    (hN1 : N1 ≤ max (6 * Real.exp 1 * G * de) B + 2)
    (hn0 : 0 ≤ n) (hN0 : 0 ≤ N) (h3 : 3 * G ≤ n) (h1 : n ≤ N * G) (h2 : N * G ≤ N1 * (n + G)) :
    n * de / ((((h + 3) / P + 6) * R * 2) * lx) ≤ N ∧ N ≤ 40 * n * de := by sorry
