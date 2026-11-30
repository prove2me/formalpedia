-- Prove2me | Theorems.hex_bd.hex_57.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_digLe___mul_iff_50a9f3ed1ffc
-- name    : P2M_GroundTheory_PAdicHodge_TeichLift_digLe___mul_iff_50a9f3ed1ffc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:37:20.918522+00:00
-- url     : https://prove2.me/theorems/bd577654-6b24-53f8-8eae-4cd1eace0462
-- title:
--   P2 M Ground Theory PAdic Hodge Teich Lift dig Le   mul iff 50a9f3ed1ffc: P2 M Ground Theory PAdic Hodge Teich Lift dig Le   mul iff 50a9f3ed1ffc
-- statement:
--   The P2 M Ground Theory PAdic Hodge Teich Lift dig Le   mul iff 50a9f3ed1ffc construction uses the P2 M Ground Theory PAdic Hodge Teich Lift dig Le   mul iff 50a9f3ed1ffc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaFixedTerm.lean#L48-L54

import Mathlib
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
import Definitions.hex_4a.hex_c4.Def_GroundTheory_PAdicHodge_DMTeichPow
import Definitions.hex_41.hex_0a.Def_GroundTheory_PAdicHodge_ExtRobbaFixedTerm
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

theorem P2M_GroundTheory_PAdicHodge_TeichLift_digLe___mul_iff_50a9f3ed1ffc {x : Γ} {Θ : ℝ} (hΘ : 0 ≤ Θ) : T.DigLe (T.π * x) Θ ↔ T.DigLe x Θ := by sorry

alias «GroundTheory».«PAdicHodge».«TeichLift».«digLe_π_mul_iff» := P2M_GroundTheory_PAdicHodge_TeichLift_digLe___mul_iff_50a9f3ed1ffc
