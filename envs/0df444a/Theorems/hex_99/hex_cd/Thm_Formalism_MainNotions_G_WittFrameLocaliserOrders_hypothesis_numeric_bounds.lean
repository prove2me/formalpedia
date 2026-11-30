-- Prove2me | Theorems.hex_99.hex_cd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hypothesis_numeric_bounds
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.hypothesis_numeric_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:19.111253+00:00
-- url     : https://prove2.me/theorems/99cdafde-c018-52ff-b77d-068fad6adbb1
-- title:
--   Witt Frame Localiser Orders: hypothesis numeric bounds
-- statement:
--   The Witt Frame Localiser Orders construction uses the hypothesis numeric bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5157-L5181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5157-L5181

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.hypothesis_numeric_bounds {n' r : ℕ} [NeZero n'] (C : ℝ) (hC : 1 ≤ C) (p : ℕ) (Fr : Frames n' r) (k L₁ N₁ G' : ℕ)
    (deg : Fin n' → ℕ) (a : ℕ) (Y : ℝ) (c0 c'' cStar : ℕ) (Dd : ℝ) (Ns : ℕ) (hp : 13 ≤ p) (hr : 2 ≤ r)
    (h : Formalism.MainNotions.SourceCleaning.HypII C (C + 1) C p Fr k L₁ N₁ G' deg a Y c0 c'' cStar Dd)
    (hX : 1 ≤ (Fr.TT.card : ℝ) * (k : ℝ) ^ 2 * Real.logb p a)
    (h1 : r ≤ N₁) (h2 : 1 ≤ L₁) (h3 : L₁ ≤ G') (h4 : Ns ≤ N₁) (h5 : Ns ≤ 2 * Fr.TT.card) (h6 : 1 ≤ Fr.J)
    (h7 : Fr.J * r ≤ Fr.TT.card) :
    Formalism.CountingSumsFrames.HypII C p r Fr.TT.card N₁ Ns Fr.J k n' L₁ G' Y a c0 c'' ⌊Dd⌋₊ cStar := by sorry
