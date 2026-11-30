-- Prove2me | Theorems.hex_9b.hex_35.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_level_degree_ge_ratio
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.level_degree_ge_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:56:30.122551+00:00
-- url     : https://prove2.me/theorems/9b354a8f-c241-5a93-98e7-c0247fc84f8c
-- title:
--   Witt Frame Localiser Orders: level degree ge ratio
-- statement:
--   The Witt Frame Localiser Orders construction uses the level degree ge ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5258-L5279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5258-L5279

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.level_degree_ge_ratio {n' r : ℕ} [NeZero n'] (CLa CD Csz : ℝ) (p : ℕ) (hp : 1 ≤ p) (Fr : Frames n' r)
    (k L₁ N₁ G' : ℕ) (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ) (c0 c'' cStar : ℕ) (Dd : ℝ) (hV : Fr.Valid L₁ N₁)
    (hr : 1 ≤ r) (h : Formalism.MainNotions.SourceCleaning.HypII CLa CD Csz p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd) (j x : ℤ)
    (hx : x ∈ Fr.letters j) (hW : ¬ Fr.IsW j x) : (a : ℝ) / (p : ℝ) ^ G' ≤ Bo p Fr deg j x := by sorry
