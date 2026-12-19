-- Prove2me | Theorems.hex_c6.hex_ec.Thm_GroundTheory_PAdicHodge_TeichLift_slope_le_slope_of_convexOn
-- name    : GroundTheory.PAdicHodge.TeichLift.slope_le_slope_of_convexOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:19.255572+00:00
-- url     : https://prove2.me/theorems/c6ec8d2d-5063-5059-9f87-7ebbbbf09934
-- title:
--   Teich Lift: slope le slope of convex On
-- statement:
--   The Teich Lift construction uses the slope le slope of convex On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L470-L476
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L470-L476

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.slope_le_slope_of_convexOn {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {a b c d : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    (f b - f a) / (b - a) ≤ (f d - f c) / (d - c) := by sorry
