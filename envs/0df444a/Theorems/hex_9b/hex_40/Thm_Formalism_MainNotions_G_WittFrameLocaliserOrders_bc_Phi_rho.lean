-- Prove2me | Theorems.hex_9b.hex_40.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_Phi_rho
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_Phi_rho
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:34:14.874055+00:00
-- url     : https://prove2.me/theorems/9b40e7e5-388f-59c2-b242-bd3d0cb2342b
-- title:
--   Witt Frame Localiser Orders: bc Phi rho
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc Phi rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4300-L4301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4300-L4301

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)
variable (hrk : r ≤ k) (c' o mu la L : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_Phi_rho {ρ : PP} (h : InWj w ρ (o + c')) : bc_Phi w Fr Q g hrk c' o mu la L ρ := by sorry
