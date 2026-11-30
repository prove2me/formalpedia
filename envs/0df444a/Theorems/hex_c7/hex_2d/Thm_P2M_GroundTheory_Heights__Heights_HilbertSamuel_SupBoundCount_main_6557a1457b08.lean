-- Prove2me | Theorems.hex_c7.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:25:26.087354+00:00
-- url     : https://prove2.me/theorems/c72d3f13-a775-5920-a814-01da4fdbe501
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count main 6557a1457b08: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count main 6557a1457b08
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count main 6557a1457b08 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count main 6557a1457b08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundCount.lean#L14-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundCount.lean#L14-L116

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_3d.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08 {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type}
    [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω) (n : ℕ) {c : ℝ} (hc : 0 < c)
    (hsup : ∀ f : MRing ι, IsMultiHomog f (blockDeg d.k₀ n) → ∀ z ∈ mcPts (mCoordIdeal d.y),
      ‖eval z (map (Int.castRingHom ℂ) f)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n f)
    {r : ℕ} {b : Fin r → MvPolynomial (Σ k, ι k) ℚ} (hb : IsSecBasisM d.y d.k₀ n b) :
    (Module.finrank ℤ (secM d.y (blockDeg d.k₀ n)) : ℝ) ≤ 2 * c ^ 2 ∧
      -(1 / 2) * Real.log (blockGram d n b).det - (Module.finrank ℤ (secM d.y (blockDeg d.k₀ n)) : ℝ) *
          Real.log (c * Real.sqrt (Module.finrank ℤ (secM d.y (blockDeg d.k₀ n)))) ≤
        smallSectionCount (IsSmallH (mCoordIdeal d.y) d.y d.A) (fun τ => secM d.y (blockDeg d.k₀ τ)) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«main» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_main_6557a1457b08
