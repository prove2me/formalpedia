-- Prove2me | Theorems.hex_6c.hex_40.Thm_cross_layer_five_point_minimum_count_and_orbit
-- name    : cross_layer_five_point_minimum_count_and_orbit
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:39:02.421967+00:00
-- url     : https://prove2.me/theorems/6c40f75f-2592-56ac-a2e2-38d54ff9ea20
-- title:
--   Minimum cross-layer affine repair of a six-point binary circuit
-- statement:
--   Fix B = {0, 1, 2, 4, 8, 15} in the four-dimensional binary base layer, with quotient dimension q ≥ 2. An exterior set repairs B if the incidence vector of B is the sum over F₂ of incidence vectors of four distinct points whose vector sum is zero, taken in B together with that exterior set. Require that the repair is not possible using any single exterior layer alone. The minimum exterior size is five; exactly 11,520(2^q−1)(2^q−2) unordered supports attain that minimum. They form one orbit under the affine permutations preserving B.
-- source:
--   Formalized research result, inventory entry P03-02.

import Definitions.hex_a4.hex_c8.Def_B66P0302
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Dedup
import Mathlib.Data.Fintype.Powerset
open P0302

theorem cross_layer_five_point_minimum_count_and_orbit (q : ℕ) (hq : 2 ≤ q) : (∀ s : Finset (Ambient q), CrossRepairSupport s → 5 ≤ s.card) ∧ (∃ s : Finset (Ambient q), CrossRepairSupport s ∧ s.card = 5) ∧ (fiveRepairSupports q).card = 11520 * (2^q - 1) * (2^q - 2) ∧ (∀ s ∈ fiveRepairSupports q, ∀ t ∈ fiveRepairSupports q, ∃ e : Equiv.Perm (Ambient q), IsAmbientAffine e ∧ (baseSupport q).image e = baseSupport q ∧ s.image e = t) := by sorry
