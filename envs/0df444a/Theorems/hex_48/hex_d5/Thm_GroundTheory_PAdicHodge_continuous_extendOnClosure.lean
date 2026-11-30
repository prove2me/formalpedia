-- Prove2me | Theorems.hex_48.hex_d5.Thm_GroundTheory_PAdicHodge_continuous_extendOnClosure
-- name    : GroundTheory.PAdicHodge.continuous_extendOnClosure
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:25:21.606718+00:00
-- url     : https://prove2.me/theorems/48d5357f-e4bd-4ef4-a8f4-65ffb71a7f58
-- title:
--   PAdic Hodge: continuous extend On Closure
-- statement:
--   The PAdic Hodge construction uses the continuous extend On Closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/NormalizedTraceClosure.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/NormalizedTraceClosure.lean#L106-L107

import Mathlib
import Definitions.hex_e1.hex_ec.Def_GroundTheory_PAdicHodge_GaloisOnCp
import Definitions.hex_a6.hex_44.Def_GroundTheory_PAdicHodge_NormalizedTraceClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open UniformSpace Topology Filter Set
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (E : IntermediateField ℚ_[p] (PadicAlgCl p))
variable (R : PadicAlgCl p → PadicAlgCl p)
variable {E R}
variable {c : ℝ} (hadd : ∀ y ∈ E, ∀ z ∈ E, R (y + z) = R y + R z)
  (hbound : ∀ y ∈ E, ‖R y‖ ≤ c * ‖y‖)
include hadd
include hbound

theorem GroundTheory.PAdicHodge.continuous_extendOnClosure : Continuous (extendOnClosure E R) := by sorry
