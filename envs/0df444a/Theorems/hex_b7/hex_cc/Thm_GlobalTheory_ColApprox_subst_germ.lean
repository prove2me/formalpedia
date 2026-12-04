-- Prove2me | Theorems.hex_b7.hex_cc.Thm_GlobalTheory_ColApprox_subst_germ
-- name    : GlobalTheory.ColApprox.subst_germ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:40.448163+00:00
-- url     : https://prove2.me/theorems/b7cc0908-b062-5b2d-80a2-be29030b18c5
-- title:
--   Col Approx: subst germ
-- statement:
--   The Col Approx construction uses the subst germ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L83-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis.lean#L83-L101

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c4.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0SubstLinearLipschitz
import Definitions.hex_a3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstTwoPointsPowerSeriesZeroOfVanishFirstAxis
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
open GlobalTheory GlobalTheory.ColApprox
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.FGDepth GlobalTheory.FactorDepth GlobalTheory.LawLog
variable {C : Type} [Field C] {d : ℕ} {τ τ' : Type}
variable [CharZero C] {n m : ℕ} (hL : PS C 1 d) (h : PS C 2 d) (k : ℕ) (g : PS C n d)
variable {hL h}

theorem GlobalTheory.ColApprox.subst_germ (cL : constantCoeff hL = 0) (ch : constantCoeff h = 0) {φ : τ → MvPowerSeries τ' C}
    (hφ : HasSubst φ) {ψ : Fin n → Fin d → MvPowerSeries τ C} {s : Fin m → Fin d → MvPowerSeries τ C}
    {t : Fin m → Fin m → Fin d → MvPowerSeries τ C} (hψ : ∀ j, NC (ψ j)) (hs : ∀ b, NC (s b))
    (ht : ∀ b b', NC (t b b')) :
    subst φ (germ hL h k g ψ s t) = germ hL h k g (fun j i => subst φ (ψ j i)) (fun b i => subst φ (s b i))
      (fun b b' i => subst φ (t b b' i)) := by sorry
