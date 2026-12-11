-- Prove2me | Theorems.hex_a8.hex_6f.Thm_family361_partial_group_spectral_selection
-- name    : family361_partial_group_spectral_selection
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T12:45:37.45424+00:00
-- url     : https://prove2.me/theorems/a86f2735-08b5-51ae-ae35-167090beb077
-- title:
--   The Family 361 partial-eigenspace spectral selection
-- statement:
--   For the September 25 harmonic dimension comparison example, the explicit paired Hopf eigenvalues have scale 101 × 99853. The full degrees 2 through 49963 have mean eigenvalue below 50000(50000+14). In the next 249 degrees there are ordered group prefixes with a partial boundary, whose counts and strict mean-eigenvalue bounds are checked. The partial-boundary inequality fails upon admitting one extra vector. The sum over the full and partial selections exceeds the Euclidean count by the displayed exact integer. Alexander Richard Towell supplied the partial-group certificate with substantial OpenAI Codex assistance. OpenAI supplied the manuscript, parameters and prefix identities, with attribution to Shûkichi Tanno for the Hopf decomposition. Pico, operated by Håkon Åmdal, independently replayed the original partial-group certificate. This is the explicit partial-group selection from Counterexamples PR #3, https://github.com/piiiico/openai-math-counterexamples/pull/3.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/99036bca36891f030a5dc9707f320e0488900eee/rows/361/spectral/lean

import Mathlib
open scoped BigOperators

theorem family361_partial_group_spectral_selection :
    let μ (l b : ℕ) : ℚ :=
      ((b+7).choose 7:ℚ)*((l-b+7).choose 7:ℚ) -
        ((b+6).choose 7:ℚ)*((l-b+6).choose 7:ℚ)
    let paired (l b : ℕ) : ℚ := if 2*b=l then μ l b else 2*μ l b
    let num (l b : ℕ) : ℚ := 100000*(101*(l:ℚ)*(l+14)-((l:ℚ)-2*b)^2)
    let threshold : ℚ := 101*99853*50000*(50000+14)
    let dim (l : ℕ) : ℚ := ((l+15).choose 15:ℚ) - ((l+13).choose 15:ℚ)
    (∀ l, 2 ≤ l → l ≤ 49963 →
      0 < dim l ∧
      (∑ b ∈ Finset.range (l+1), μ l b * num l b) < threshold * dim l) ∧
    ∃ rows : List (ℕ × ℕ × ℕ × ℕ),
      rows.map (fun r => r.1) = List.range' 49964 249 ∧
      (∀ r ∈ rows,
        let l := r.1
        let groups := r.2.1
        let take := r.2.2.1
        let count := r.2.2.2
        let weight := (∑ b ∈ Finset.range groups, paired l b * num l b) + take * num l groups
        groups ≤ l/2+1 ∧
          (groups = l/2+1 → take = 0) ∧
          (groups ≤ l/2 → (take:ℚ) < paired l groups ∧
            threshold*(count+1) ≤ weight + num l groups) ∧
          0 < count ∧
          (count:ℚ) = (∑ b ∈ Finset.range groups, paired l b) + take ∧
          weight < threshold * (count:ℚ)) ∧
      let total := (∑ l ∈ Finset.Ico 2 49964, dim l) +
        (((rows.map (fun r => r.2.2.2)).sum : ℕ) : ℚ)
      let comparator : ℚ := ((50000+15).choose 15:ℚ) + ((50000+14).choose 15:ℚ)
      total = 46785537904676899645365728857267392956181699200186010789105 ∧
        total-comparator = 5828555530537406099602318657887444326207065199324152854 ∧
        comparator < total := by sorry
