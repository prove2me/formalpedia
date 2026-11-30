-- Prove2me | Theorems.hex_88.hex_fd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_explicit_minor_order_positive
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.explicit_minor_order_positive
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:01:52.635266+00:00
-- url     : https://prove2.me/theorems/88fdf3a6-cf4b-4157-b938-32a9b7bc412a
-- title:
--   Witt Frame Localiser Orders: explicit minor order positive
-- statement:
--   The Witt Frame Localiser Orders construction uses the explicit minor order positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3866-L3913
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3866-L3913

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p n') O] {k r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.explicit_minor_order_positive (S : UniformizedDVR p O) (hrk : r ≤ k) (hn : Even n') (Fr : Frames n' r)
    (g : Matrix (Fin k) (Fin k) (WF p n')) {g' : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hg' : IsGLW g')
    (s : Fin n') (hs : Even s.val) (hA : RowsEvenTopsBefore Fr (s.val : ℤ)) (c : Fin k) :
    ordGe p n' O S.w n' r g' (firstKeyMinor p O Fr hrk g (s.val : ℤ) c) 1 := by sorry
