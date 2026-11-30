-- Prove2me | Theorems.hex_c3.hex_00.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_orbit_interval
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_orbit_interval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:58:29.360767+00:00
-- url     : https://prove2.me/theorems/c3000b49-ddfe-59dc-94cf-d9788ccacb0f
-- title:
--   Witt Frame Localiser Orders: bd orbit interval
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd orbit interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1939-L1942
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1939-L1942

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_orbit_interval {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (L₂ K r : ℕ) (de h x : ℝ) (hL : L₂ ≤ n')
    (hg : IsGoodOrbit n' TT L₂ K r de h x) (y : ℤ) :
    ((Finset.Ico y (y + L₂)).filter fun t => posOf n' t ∈ TT).card ≤ K := by sorry
