-- Prove2me | Theorems.hex_88.hex_34.Thm_MarkovScattering_PhotonExchangeOrders_sum_order_pairs_by_relative_order
-- name    : MarkovScattering.PhotonExchangeOrders.sum_order_pairs_by_relative_order
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T05:43:06.626411+00:00
-- url     : https://prove2.me/theorems/8834fa91-072c-5150-901d-2dde77195554
-- title:
--   Regroup a finite group sum by relative order
-- statement:
--   For any finite group, sum a weight over all ordered pairs of elements. The same total results when the second element is specified by its product with the inverse of the first on the left. Weights can belong to any commutative additive monoid.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/814c735e5e3e5c4ca4d0d8c07230971078a4c100/MarkovScattering/PhotonExchangeOrders.lean#L31-L42

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

set_option autoImplicit false

open scoped BigOperators Nat

variable {K G : Type*}

theorem MarkovScattering.PhotonExchangeOrders.sum_order_pairs_by_relative_order [Group G] [Fintype G] [AddCommMonoid K]
    (F : G → G → K) :
    (∑ a, ∑ b, F a b) = ∑ r, ∑ a, F a (a * r) := by sorry
