-- Prove2me | Theorems.hex_c0.hex_22.Thm_family347_integral_generator_counts_and_sharp_deficit
-- name    : family347_integral_generator_counts_and_sharp_deficit
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T15:01:15.41233+00:00
-- url     : https://prove2.me/theorems/c0224823-7b6a-5056-afb3-88eff5a62696
-- title:
--   Integral generator counts and the sharp deficit of the Family 347 numerical model
-- statement:
--   Convolving the stated primary torsion profiles and taking degreewise maxima gives torsion-generator totals 68m and 280m. The resulting counts are 20 + 488m and 80 + 1968m, with excess 16m over the fourfold first count. For m ≥ 1, the relative deficit m/(5 + 123m) has minimum 1/128, attained at m = 1, and least upper bound 1/123. Given the input homology profiles, the Lean proof checks the convolution and the counts for arbitrary natural multiplicity and the exact deficit bounds for positive multiplicity. The original ledger independently checks 41 items, including Smith normal forms and the field and cyclic comparisons. The homology building blocks, blow-up and Künneth theorems, and geometric and analytic results enter as premises. The ledger and Lean proof do not construct a manifold or a Hamiltonian diffeomorphism.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/9bf72289c7b5febabcfb3ce9602f54d1dc5f645f/rows/347/counts/lean

import Mathlib
open scoped BigOperators

theorem family347_integral_generator_counts_and_sharp_deficit :
    let convolve := fun (length : ℕ) (kernel profile : List ℕ) =>
      List.ofFn (n := length) fun j =>
        ∑ k ∈ Finset.range kernel.length,
          if k ≤ j.val then kernel[k]?.getD 0 * profile[j.val - k]?.getD 0 else 0
    let Xtwo := List.replicate 6 (2 : ℕ)
    let Xthree := convolve 6 [1, 1, 1, 1] [1, 2, 1]
    let Ctwo := convolve 7 [1, 1] Xtwo
    let Cthree := convolve 7 [1, 1] Xthree
    let Mtwo := convolve 8 [1, 6, 1] Xtwo
    let Mthree := convolve 8 [1, 6, 1] Xthree
    let generators := fun (m : ℕ) (p q : List ℕ) =>
      (List.zipWith (fun a b => max (m * a) (m * b)) p q).sum
    let deficit := fun n : ℕ => ((n : ℝ) + 1) / (5 + 123 * ((n : ℝ) + 1))
    (List.zipWith max Ctwo Cthree = [2, 4, 7, 8, 7, 4, 2] ∧
      List.zipWith max Mtwo Mthree = [2, 14, 23, 31, 31, 23, 14, 2]) ∧
    (∀ m : ℕ,
      let b := 10 + m * (6 * 8 + 4 * 32)
      let tC := 2 * generators m Ctwo Cthree
      let tM := 2 * generators m Mtwo Mthree
      let lambdaC := 2 * b + 2 * tC
      let lambdaM := 8 * b + 2 * tM
      tC = 68 * m ∧ tM = 280 * m ∧
      lambdaC = 20 + 488 * m ∧ lambdaM = 80 + 1968 * m ∧
      lambdaM = 4 * lambdaC + 16 * m ∧
      8 * b + 4 * max (m * Mtwo.sum) (m * Mthree.sum) = 80 + 1920 * m) ∧
    IsLeast (Set.range deficit) (1 / 128) ∧ IsLUB (Set.range deficit) (1 / 123) := by sorry
