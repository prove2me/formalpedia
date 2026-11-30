-- Prove2me | Theorems.hex_55.hex_f1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_class
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_class
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:58:49.384588+00:00
-- url     : https://prove2.me/theorems/55f1857f-9053-50f1-b9bc-d290c8f049ae
-- title:
--   Witt Frame Localiser Orders: bf class
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2329-L2347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2329-L2347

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
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_class {b : ℤ} (h : bf_MT TT r u b) (hu : 1 ≤ u) {y : ℤ} (hy : posOf n' y ∈ TT) (h1 : b ≤ y)
    (h2 : y < b + ((6 * r + 1 : ℕ) : ℤ) * u) :
    ∃ c, Even c ∧ 1 ≤ c ∧ c ≤ 6 * r + 1 ∧ y = bf_tp TT u b c := by sorry
