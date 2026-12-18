-- Prove2me | Theorems.hex_cf.hex_2c.Thm_Prove2MeAthanasiadisChapotonPolar_all_dilations
-- name    : Prove2MeAthanasiadisChapotonPolar.all_dilations
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:30:45.0514+00:00
-- url     : https://prove2.me/theorems/cf2c9551-4186-5b67-b10f-199194bdfbde
-- title:
--   Equinumerosity of lattice points in all integral dilations
-- statement:
--   For every finite ground set and reflexive transitive relation, every nonnegative integral dilation of the polar preorder hull has as many lattice points as the corresponding dilation of the reversed hull. Both sets are finite. [Original source](https://arxiv.org/html/2605.26916v1#S6) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/athanasiadis-chapoton-polar-duality/FORMALIZATION.md)
-- source:
--   Athanasiadis and Chapoton, Conjecture 6.2, and Luo, Problem 5.2, https://arxiv.org/html/2605.26916v1#S6

import Definitions.hex_07.hex_d8.Def_Prove2MeAthanasiadisChapotonPolar

open Prove2MeAthanasiadisChapotonPolar

open scoped BigOperators

theorem Prove2MeAthanasiadisChapotonPolar.all_dilations {V : Type*} [Fintype V] (r : V → V → Prop)
    (_href : ∀ u, r u u) (_htrans : ∀ u v w, r u v → r v w → r u w) (m : ℕ) :
    (latticePoints r m).Finite ∧ (latticePoints (flip r) m).Finite ∧
      (latticePoints r m).ncard = (latticePoints (flip r) m).ncard := by sorry
