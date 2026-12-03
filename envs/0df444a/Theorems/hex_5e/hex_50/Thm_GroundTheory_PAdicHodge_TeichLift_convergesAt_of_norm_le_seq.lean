-- Prove2me | Theorems.hex_5e.hex_50.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_norm_le_seq
-- name    : GroundTheory.PAdicHodge.TeichLift.convergesAt_of_norm_le_seq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:46:11.998178+00:00
-- url     : https://prove2.me/theorems/5e501e44-1542-56d0-a1a0-8b5fc7c26f3f
-- title:
--   Teich Lift: converges At of norm le seq
-- statement:
--   The Teich Lift construction uses the converges At of norm le seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean#L31-L34

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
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
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.convergesAt_of_norm_le_seq {a a' : ℤ → L} {ρ : ℝ} (ha : ConvergesAt a ρ)
    (h : ∀ n, ‖a' n‖ ≤ ‖a n‖) (hρ : 0 < ρ) : ConvergesAt a' ρ := by sorry
