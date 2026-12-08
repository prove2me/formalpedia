-- Prove2me | Theorems.hex_5a.hex_b2.Thm_Prove2MeAthanasiadisChapotonPolar_geometric_transfer
-- name    : Prove2MeAthanasiadisChapotonPolar.geometric_transfer
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:31:33.13+00:00
-- url     : https://prove2.me/theorems/5ab20c72-fb49-5ca8-abbb-bbdbffec8fa6
-- title:
--   A lattice-preserving homogeneous homeomorphism
-- statement:
--   For each finite preorder there is a homeomorphism of the ambient real space that commutes with multiplication by every nonnegative scalar, sends the hull onto its reversed hull, and maps the integer lattice bijectively to itself. [Original source](https://arxiv.org/html/2605.26916v1#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/FORMALIZATION.md)
-- source:
--   Athanasiadis and Chapoton, Conjecture 6.2, and Luo, Problem 5.2, https://arxiv.org/html/2605.26916v1#S6

import Definitions.hex_07.hex_d8.Def_Prove2MeAthanasiadisChapotonPolar

open Prove2MeAthanasiadisChapotonPolar

open scoped BigOperators

theorem Prove2MeAthanasiadisChapotonPolar.geometric_transfer {V : Type*} [Fintype V] (r : V → V → Prop)
    (_href : ∀ u, r u u) (_htrans : ∀ u v w, r u v → r v w → r u w) :
    ∃ F : (V → ℝ) ≃ₜ (V → ℝ),
      (∀ (a : ℝ), 0 ≤ a → ∀ x : V → ℝ, F (a • x) = a • F x) ∧
      F '' polar r = polar (flip r) ∧
      F '' Set.range (intCast (V:=V)) = Set.range (intCast (V:=V)) := by sorry
