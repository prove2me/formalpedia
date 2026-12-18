-- Prove2me | Theorems.hex_d3.hex_70.Thm_P08_ClosedExtensionIffAvoidsReachable
-- name    : P08_ClosedExtensionIffAvoidsReachable
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T08:21:04.152623+00:00
-- url     : https://prove2.me/theorems/d370c696-aada-5e22-9966-41b940526330
-- title:
--   An edge-closed set extends required vertices while avoiding forbidden vertices exactly when none is reachable
-- statement:
--   For an arbitrary binary relation on any type, there exists a successor-closed set containing every required element and excluding every forbidden element if and only if no forbidden element is reachable from a required element. Reachability includes paths of length zero, so a required element that is also forbidden prevents an extension. This is a standard reachability-closure component of a projected minimum-cut investigation; it does not itself prove a min-cut correspondence, enumeration algorithm or delay bound.
-- source:
--   P08 residual-closure component. Standard reachability closure; no claim of mathematical originality.

import Definitions.hex_77.hex_bb.Def_P08_ReachabilityClosure

theorem P08_ClosedExtensionIffAvoidsReachable {V : Type*} (R : V → V → Prop) (yes no : Set V) :
    (∃ S : Set V,
      yes ⊆ S ∧
      (∀ ⦃x y⦄, x ∈ S → R x y → y ∈ S) ∧
      (∀ x, x ∈ S → x ∈ no → False)) ↔
    ∀ y, y ∈ no → y ∉ FixedCutProjection.reachFrom R yes := by sorry
