-- Prove2me | Theorems.hex_86.hex_35.Thm_GlobalTheory_PlaceInt_ThetaInt_toK_ev
-- name    : GlobalTheory.PlaceInt.ThetaInt.toK_ev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:00:23.963933+00:00
-- url     : https://prove2.me/theorems/8635cb35-6929-5568-9cd6-69f53b3b76e8
-- title:
--   Theta Int: to K ev
-- statement:
--   The Theta Int construction uses the to K ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L23-L27

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.ThetaInt
variable {V : Type} [CommRing V] {d : ℕ} (K : Type) [CommRing K] [Algebra ℚ K] [Algebra V K]
omit [Algebra ℚ K]

theorem GlobalTheory.PlaceInt.ThetaInt.toK_ev {m n : ℕ} (b : Fin m → Pt V n d) (hb : ∀ j, GP (b j)) (f : PS V m d) :
    FB.toK K (ev b f) = ev (fun j => mp K (b j)) (FB.toK K f) := by sorry
