-- Prove2me | Theorems.hex_6f.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_rank_le_ce64d2d95b59
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_rank_le_ce64d2d95b59
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:45:48.168945+00:00
-- url     : https://prove2.me/theorems/6f2c6764-60ca-58c2-a442-75c01f7316d9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count rank le ce64d2d95b59: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count rank le ce64d2d95b59
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count rank le ce64d2d95b59 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Count rank le ce64d2d95b59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L211-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SupBoundCountLattice.lean#L211-L303

import Mathlib
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Definitions.hex_46.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMinkowskiCount
import Definitions.hex_3c.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_CovolumeGram
import Definitions.hex_d3.hex_26.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeStB
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
variable {D : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_rank_le_ce64d2d95b59 (d : HSMBlockDatum D K ι Ω) (n : ℕ) {r : ℕ} (f : Fin r → MRing ι)
    (hf : ∀ k, IsMultiHomog (f k) (blockDeg d.k₀ n)) (hli : LinearIndependent ℤ fun k => aeval d.y (f k))
    {c : ℝ} (hc : 0 < c)
    (hsup : ∀ F : MRing ι, IsMultiHomog F (blockDeg d.k₀ n) → ∀ z ∈ mcPts (mCoordIdeal d.y),
      ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n ≤ c * blockL2Norm d n F) :
    (r : ℝ) ≤ 2 * c ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundCount».«rank_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_rank_le_ce64d2d95b59
