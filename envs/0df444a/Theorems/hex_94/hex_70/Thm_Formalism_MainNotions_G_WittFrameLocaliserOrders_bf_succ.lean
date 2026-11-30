-- Prove2me | Theorems.hex_94.hex_70.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_succ
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:11:31.884145+00:00
-- url     : https://prove2.me/theorems/94702db1-3dbc-529a-9f45-63945270c3e4
-- title:
--   Witt Frame Localiser Orders: bf succ
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2843-L2858
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2843-L2858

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
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_succ (J : ℕ) (hJ : 1 ≤ J) (j : ℤ) :
    ((j + 1) / (J : ℤ) = j / J ∧ ((j + 1) % (J : ℤ)).toNat = (j % (J : ℤ)).toNat + 1 ∧
      (j % (J : ℤ)).toNat + 1 < J) ∨
    ((j + 1) / (J : ℤ) = j / J + 1 ∧ ((j + 1) % (J : ℤ)).toNat = 0 ∧ (j % (J : ℤ)).toNat + 1 = J) := by sorry
