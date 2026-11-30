-- Prove2me | Theorems.hex_cf.hex_95.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiser_eq_expression
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_eq_expression
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:02.322458+00:00
-- url     : https://prove2.me/theorems/cf95514b-efbe-526e-b6ed-5791725eb2f6
-- title:
--   Witt Frame Localiser Orders: localiser eq expression
-- statement:
--   The Witt Frame Localiser Orders construction uses the localiser eq expression property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L559-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L559-L563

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.localiser_eq_expression (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {n' r : ℕ}
    [NeZero n'] (Fr : Frames n' r) {k : ℕ} (g : Matrix (Fin k) (Fin k) (WF p f)) :
    Rloc p f O Fr g = localiserExpression (fun (j : ℕ) (l : Fin r) (b : Fin k) => xg p f O n' g (Fr.fr (j : ℤ) l.val) b)
      (fun (j : ℕ) (l : Fin r) => p ^ (zF Fr (j : ℤ) - Fr.fr (j : ℤ) l.val).toNat) (fun j : ℕ => Qj Fr p (j : ℤ)) Fr.J := by sorry
