-- Prove2me | Theorems.hex_c0.hex_43.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_upperPart_le
-- name    : GroundTheory.PAdicHodge.TeichLift.gaussNorm_upperPart_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:56.522334+00:00
-- url     : https://prove2.me/theorems/c043e120-6e96-4476-9164-9c32f928b30f
-- title:
--   Teich Lift: gauss Norm upper Part le
-- statement:
--   The Teich Lift construction uses the gauss Norm upper Part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L82-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaEigenGlue.lean#L82-L90

import Mathlib
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {T}

theorem GroundTheory.PAdicHodge.TeichLift.gaussNorm_upperPart_le {b : T.B} (hb : T.ConvAll b) {r r' : ℝ} (h0 : 0 < r)
    (hle : r ≤ r') (h1 : r' < 1) :
    gaussNorm (T.coeffB (T.upperPart b)) r ≤ gaussNorm (T.coeffB b) r' := by sorry
