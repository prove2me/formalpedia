-- Prove2me | Theorems.hex_80.hex_af.Thm_Kyprianou_Ch06_finiteIncrementBlockReconstruction
-- name    : Kyprianou.Ch06.finiteIncrementBlockReconstruction
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T10:20:52.065301+00:00
-- url     : https://prove2.me/theorems/80af9e19-3f64-5eed-a290-bc752e32b3d1
-- title:
--   Finite increment block reconstruction
-- statement:
--   There is a measurable reconstruction of each relative path value from a finite consecutive block of increments by telescoping.
-- source:
--   Kyprianou (2006), Exercise 6.9(ii), solution p. 335

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Intervals
open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem finiteIncrementBlockReconstruction (k l : Nat) :
    ∃ F : (Fin l → Real) → Nat → Real,
      (∀ j, Measurable (fun v => F v j)) ∧
      (∀ S : Nat → Real, ∀ j ≤ l,
        F (fun i : Fin l => S (k+i.val+1)-S (k+i.val)) j = S (k+j)-S k) := by
  sorry
end Kyprianou.Ch06
