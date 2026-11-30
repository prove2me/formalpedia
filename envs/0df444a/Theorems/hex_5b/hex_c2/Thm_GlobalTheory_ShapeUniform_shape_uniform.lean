-- Prove2me | Theorems.hex_5b.hex_c2.Thm_GlobalTheory_ShapeUniform_shape_uniform
-- name    : GlobalTheory.ShapeUniform.shape_uniform
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:00:11.907198+00:00
-- url     : https://prove2.me/theorems/5bc26046-13c8-5980-aae9-3e84e186a1ab
-- title:
--   Shape Uniform: shape uniform
-- statement:
--   The Shape Uniform construction uses the shape uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L389-L431
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ThreeLeSplitAt.lean#L389-L431

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CapLeWidth
import Definitions.hex_05.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThreeLeSplitAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory GlobalTheory.ShapeUniform
variable {eps : ℝ} (Fm : FamP eps) {x : ℝ}

theorem GlobalTheory.ShapeUniform.shape_uniform : ∀ eps : ℝ, ∃ x0 : ℝ, ∀ (Fm : FamP eps), ∀ x ≥ x0, Fm.x1 < x → ∀ (i : Fm.Ix x) (Ee : OrbitPlaces.Ent (Fm.D x i)), OrbitPlaces.Shape (Fm.D x i) (Fm.L x i) (Fm.Gx x i) Ee ∧ (∀ u, ∀ j < (Fm.D x i).R.m, ∀ t ∈ (Fm.D x i).host.TT, Ee.row u j (false, t) 0 - Ee.row u j (false, t) 1 ≤ 2 * (Fm.L x i).sc.a) ∧ 3 ≤ (Fm.D x i).host.splitBound := by sorry
