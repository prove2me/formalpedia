-- Prove2me | Theorems.hex_62.hex_bb.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_add
-- name    : GroundTheory.PAdicHodge.TeichLift.DigLe.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:22:32.494132+00:00
-- url     : https://prove2.me/theorems/62bb34d0-d3e9-47bb-8105-880a1e5bd8d9
-- title:
--   Dig Le: add
-- statement:
--   The Dig Le construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L38-L40

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
import Theorems.hex_fe.hex_6c.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_add
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add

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

theorem GroundTheory.PAdicHodge.TeichLift.DigLe.add {x y : Γ} {Θ : ℝ} (hx : T.DigLe x Θ) (hy : T.DigLe y Θ) : T.DigLe (x + y) Θ := by sorry
