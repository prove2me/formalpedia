-- Prove2me | Theorems.hex_9c.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_mul_5ca90682f1b6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_mul_5ca90682f1b6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:27:31.477895+00:00
-- url     : https://prove2.me/theorems/9c0ee089-71c6-4aaa-9bf2-4bc28766b1b3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat mul 5ca90682f1b6: P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat mul 5ca90682f1b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat mul 5ca90682f1b6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel chart Lat mul 5ca90682f1b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L17-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsCoordNeZero.lean#L17-L33

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_mul_5ca90682f1b6 {y : (Σ k, ι k) → Ω} {a : K → ℤ} {n m : ℕ} {s t : Ω} (hs : s ∈ chartLat y a n)
    (ht : t ∈ chartLat y a m) : s * t ∈ chartLat y a (n + m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«chartLat_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_mul_5ca90682f1b6
