-- Prove2me | Theorems.hex_78.hex_a1.Thm_GlobalTheory_PlaceInt_ThetaInt_ev_mem
-- name    : GlobalTheory.PlaceInt.ThetaInt.ev_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:59:20.717494+00:00
-- url     : https://prove2.me/theorems/78a15e87-17e4-5813-a2fa-0eb723567ab6
-- title:
--   Theta Int: ev mem
-- statement:
--   The Theta Int construction uses the ev mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/GaugeThirdDifferenceSymmetryIntegralExponentials.lean#L93-L98

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.PlaceInt.ThetaInt.ev_mem (hi : Function.Injective (algebraMap V K)) {m n : ℕ} (b : Fin m → Pt V n d) (hb : ∀ j, GP (b j))
    {g : PS K m d} (hg : g ∈ intExp V d K hi m) : ev (fun j => mp K (b j)) g ∈ intExp V d K hi n := by sorry
