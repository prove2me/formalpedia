-- Prove2me | Theorems.hex_6a.hex_2b.Thm_PvsNP_BoundedWritePhaseSums_bounded_chronological_overwrites_from_suffix_sums
-- name    : PvsNP.BoundedWritePhaseSums.bounded_chronological_overwrites_from_suffix_sums
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T14:37:23.836484+00:00
-- url     : https://prove2.me/theorems/6a2bd1d7-5398-5b73-a0c3-5b7bf9218265
-- title:
--   Bounded chronological overwrite from suffix-count sums
-- statement:
--   Let a finite chronological sequence contain omitted updates and actual rational-valued writes, starting at an arbitrary initial value. If at most B writes occur, use the polynomial with value 1 at zero and roots 1 through B. Multiply the initial value by this polynomial at the total write count. Multiply every actual write by the polynomial at its strict suffix write count and sum the terms. The result equals exact sequential overwriting. An explicit write of zero can erase an earlier nonzero value.
-- source:
--   Native log-square coordinate certificates and interval boundary replay. https://prove2.me/theorems/7562e912-681a-55c0-aea8-53c3088fd563

import Mathlib

set_option autoImplicit false

theorem PvsNP.BoundedWritePhaseSums.bounded_chronological_overwrites_from_suffix_sums (bound : ℕ) (events : List (Option ℚ)) (initial : ℚ)
    (within : (events.filter Option.isSome).length ≤ bound) :
    let zeroWeight := fun (count : ℕ) =>
      ∏ i ∈ Finset.Icc 1 bound, (1 - (count : ℚ) / (i : ℚ))
    let sumOfWrites := ((List.range events.length).map (fun s =>
      (events[s]?.join).getD 0 *
        zeroWeight (((events.drop (s+1)).filter Option.isSome).length))).sum
    initial * zeroWeight ((events.filter Option.isSome).length) + sumOfWrites =
      events.foldl (fun old update => update.getD old) initial := by
  sorry
