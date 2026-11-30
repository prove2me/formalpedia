-- Prove2me | Theorems.hex_55.hex_e2.Thm_Annulus_carrier_band
-- name    : Annulus.carrier_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:13:56.923873+00:00
-- url     : https://prove2.me/theorems/55e2a256-cd52-4e7d-8b54-baffbe211f6f
-- title:
--   Annulus: carrier band
-- statement:
--   Lemma 4.8: the carrier band of a maximal surviving candidate pair is almost hole.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L98-L221
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Carrier.lean#L98-L221

module
public import Definitions.hex_cd.hex_67.Def_PlanksLean_Overlap_Cells
public import Definitions.hex_f8.hex_7d.Def_PlanksLean_Overlap_Carrier
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]
set_option maxHeartbeats 2000000

theorem Annulus.carrier_band (P : ι → Plank) {w : ℝ} (hw0 : 0 < w) (hw : EqualWidth P w)
    (hsep : AngleSep P w) {S : Finset ι} {k l : ι} (hcand : IsCandidate P k l)
    (hnr : ¬ IsRemovable P k l)
    (hmax : ∀ m ∈ S, IsCandidate P k m →
      |inner ℝ (J (P k).n) (P m).n| ≤ |inner ℝ (J (P k).n) (P l).n|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      volume (carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) \
          holeS P S) ≤
        ENNReal.ofReal (kTau * (8 * kRho ^ 2 * |inner ℝ (J (P k).n) (P l).n|)) ∧
      carrierBand (P k) σ (7 / 100 * kRho * |inner ℝ (J (P k).n) (P l).n|) ⊆ ball 0 1 := by sorry
