-- Prove2me | Theorems.hex_cb.hex_8f.Thm_PvsNP_DyadicObservableFactor_linear_observable_interval_composes
-- name    : PvsNP.DyadicObservableFactor.linear_observable_interval_composes
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T11:03:45.6755+00:00
-- url     : https://prove2.me/theorems/cb8fadd3-0c1e-5e6e-84af-7ce397a85db4
-- title:
--   The residual of a linear observable across two intervals composes exactly
-- statement:
--   Let an observable take arbitrary states to an additive commutative group, and let A be an additive endomorphism of that group. The residual for an interval of length d is the observable at the end minus A to the d applied to the observable at the start. For any three states and two lengths, prove that the residual of the joined interval equals the second residual plus the first residual propagated through the second interval. No requirement on the full states is needed.
-- source:
--   An additive composition identity used for symbolic proofs of an observed component across a binary interval tree.

import Mathlib

set_option autoImplicit false

theorem PvsNP.DyadicObservableFactor.linear_observable_interval_composes {S V : Type} [AddCommGroup V] (operator : AddMonoid.End V)
    (observe : S → V) (a b : ℕ) (first middle last : S) :
    observe last - (operator^(a+b)) (observe first) =
      (observe last - (operator^b) (observe middle)) +
        (operator^b) (observe middle - (operator^a) (observe first)) := by sorry
