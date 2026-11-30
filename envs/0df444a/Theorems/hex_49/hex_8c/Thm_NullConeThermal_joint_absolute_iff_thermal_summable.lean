-- Prove2me | Theorems.hex_49.hex_8c.Thm_NullConeThermal_joint_absolute_iff_thermal_summable
-- name    : NullConeThermal.joint_absolute_iff_thermal_summable
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T00:48:04.24498+00:00
-- url     : https://prove2.me/theorems/498cbeed-7189-4fbe-9222-c50aea945b45
-- title:
--   Absolute summability of the joint cut in Eq. (5.44)
-- statement:
--   Let the thermal weights be nonnegative. Suppose the absolute diamond coefficients have finite sum and one coefficient is nonzero. The family of absolute joint terms over all thermal and diamond indices is summable if and only if the thermal weights are summable.
-- source:
--   Szymon Prajs, audit of §5.2 and Eq. (5.44), disjoint thermal and diamond cuts. Take the diamond coefficients to be the weighted centered insertion. A nonzero column detects the thermal sum; the product bound proves the converse. https://github.com/sprajs/quantum-gravity/blob/f4eb95a809c69cafe021d926aa999c16a8001c0d/audit/05-2.md

import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.Normed.Ring.InfiniteSum

theorem NullConeThermal.joint_absolute_iff_thermal_summable {ι κ : Type*} (w : ι → ℝ) (a : κ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (diamond : Summable (fun j => |a j|))
    (nonzero : ∃ j, a j ≠ 0) :
    Summable (fun x : ι × κ => |w x.1 * a x.2|) ↔ Summable w := by sorry
