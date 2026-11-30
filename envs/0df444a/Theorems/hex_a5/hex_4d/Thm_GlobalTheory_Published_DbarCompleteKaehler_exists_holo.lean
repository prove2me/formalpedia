-- Prove2me | Theorems.hex_a5.hex_4d.Thm_GlobalTheory_Published_DbarCompleteKaehler_exists_holo
-- name    : GlobalTheory.Published.DbarCompleteKaehler.exists_holo
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:58:33.704269+00:00
-- url     : https://prove2.me/theorems/a54da2dd-3678-5c54-b3ca-73277e7b1994
-- title:
--   Dbar Complete Kaehler: exists holo
-- statement:
--   The Dbar Complete Kaehler construction uses the exists holo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L374-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsCompleteOfCompactBalls.lean#L374-L421

import Mathlib
import Definitions.hex_e9.hex_5b.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_EuclideanAtlasPointwiseNormSqUnitSection
import Definitions.hex_41.hex_ea.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxF
import Definitions.hex_da.hex_a8.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_CommFderivApply
import Definitions.hex_61.hex_ca.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompleteOfCompactBalls_ec0e3d2d5aa980ac
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Published
open MeasureTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.L2Kaehler
open scoped ENNReal

theorem GlobalTheory.Published.DbarCompleteKaehler.exists_holo (hP : DbarCompleteKaehler)
    {n : ℕ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] {ι La : Type} [AddCommGroup La]
    (A : WeightedAtlas n Y ι La) (H : ι → Y → Matrix (Fin n) (Fin n) ℂ)
    (la : La) (ps : Y → ℝ) (ε : ℝ) (F₀ : ι → Y → ℂ)
    (hK : IsKaehler A H) (hc : IsComplete A H) (hps : A.SmoothFn ps) (hε : 0 < ε)
    (hcurv : ∀ i y, y ∈ (A.chart i).source → ∀ ξ : Fin n → ℂ,
      ε * herm (H i y) ξ ≤ A.leviAt i (fun x => A.ph la i x + ps x) y ξ)
    (hF : A.IsSSec (A.kap + la) F₀)
    (hfin : ∫⁻ y, ENNReal.ofReal (formNsq A H la (dbar A F₀) y * Real.exp (-ps y)) ∂A.mu < ⊤) :
    ∃ F : ι → Y → ℂ, A.IsSec (A.kap + la) F ∧
      ∫⁻ y, ENNReal.ofReal (A.nsq (A.kap + la) (F₀ - F) y * Real.exp (-ps y)) ∂A.mu ≤
        ENNReal.ofReal ε⁻¹ *
          ∫⁻ y, ENNReal.ofReal (formNsq A H la (dbar A F₀) y * Real.exp (-ps y)) ∂A.mu := by sorry
