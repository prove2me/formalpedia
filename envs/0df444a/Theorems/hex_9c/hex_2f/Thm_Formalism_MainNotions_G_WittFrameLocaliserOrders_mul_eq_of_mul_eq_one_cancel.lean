-- Prove2me | Theorems.hex_9c.hex_2f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_mul_eq_of_mul_eq_one_cancel
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.mul_eq_of_mul_eq_one_cancel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:04:19.584824+00:00
-- url     : https://prove2.me/theorems/9c2f3506-1d33-4e3d-b571-e98617871802
-- title:
--   Witt Frame Localiser Orders: mul eq of mul eq one cancel
-- statement:
--   The Witt Frame Localiser Orders construction uses the mul eq of mul eq one cancel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3453-L3454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3453-L3454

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.mul_eq_of_mul_eq_one_cancel {R : Type*} [CommRing R] (a b M A : R) (hab : a * b = 1) : M * A = A * (a * (b * M)) := by sorry
