-- Prove2me | Theorems.hex_87.hex_20.Thm_FiniteFunctionMatrix_det_one_sub_smul_transition
-- name    : FiniteFunctionMatrix.det_one_sub_smul_transition
-- status  : Proved
-- author  : @studer
-- created : 2026-12-12T16:30:15.530682+00:00
-- url     : https://prove2.me/theorems/8720dfaa-10e5-5d17-9cec-5d0e8a8df13c
-- title:
--   Cycle factorization of the determinant of a finite self-map
-- statement:
--   Let $f:S\to S$ be a self-map of a finite set, and let $P_{ij}$ be $1$ if $f(i)=j$ and $0$ otherwise. Over any commutative ring, for every scalar $t$,
--   $$
--   \det(I-tP)=\prod_{C}(1-t^{|C|}),
--   $$
--   where the product runs over the directed cycles of $f$, including singleton cycles at fixed points. The cycle index in Lean is the quotient of the periodic points by the same-cycle equivalence for their induced permutation.
-- source:
--   Classical finite functional graph cycle factorization, Lean handoff K6. Supplement to the finite self-map fixed-point trace identity.

import Mathlib
open scoped BigOperators Classical

theorem FiniteFunctionMatrix.det_one_sub_smul_transition {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : ι → ι) (t : R) :
    let P : Matrix ι ι R := fun i j => if f i = j then 1 else 0
    let σ := (Function.bijOn_periodicPts f).equiv f
    let cycleOf := Quotient.mk (Equiv.Perm.SameCycle.setoid σ)
    (1 - t • P).det =
      ∏ c ∈ Finset.univ.image cycleOf,
        (1 - t ^ Nat.card {x : Function.periodicPts f // cycleOf x = c}) := by sorry
