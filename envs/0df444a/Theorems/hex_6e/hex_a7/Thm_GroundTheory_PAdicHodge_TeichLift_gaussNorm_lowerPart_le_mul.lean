-- Prove2me | Theorems.hex_6e.hex_a7.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_lowerPart_le_mul
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_lowerPart_le_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:48.328136+00:00
-- url     : https://prove2.me/theorems/6ea76444-82da-5be8-b2fd-7dd5bfe7a4af
-- title:
--   Teich Lift: gauss Norm lower Part le mul
-- statement:
--   The Teich Lift construction uses the gauss Norm lower Part le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentBounded.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentBounded.lean#L28-L47

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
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
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_lowerPart_le_mul {b : T.B} (hb : T.ConvAll b) {r r' : ℝ} (h0 : 0 < r')
    (hle : r' ≤ r) (h1 : r' < 1) :
    gaussNorm (T.coeffB (T.lowerPart b)) r ≤ (r' / r) * gaussNorm (T.coeffB b) r' := by sorry
