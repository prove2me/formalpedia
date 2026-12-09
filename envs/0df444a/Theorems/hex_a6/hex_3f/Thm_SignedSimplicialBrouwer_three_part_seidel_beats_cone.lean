-- Prove2me | Theorems.hex_a6.hex_3f.Thm_SignedSimplicialBrouwer_three_part_seidel_beats_cone
-- name    : SignedSimplicialBrouwer.three_part_seidel_beats_cone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:53:58.256964+00:00
-- url     : https://prove2.me/theorems/a63f1b53-0def-5134-a83d-7a83fe13cbdd
-- title:
--   Three part seidel beats cone: Exact 3-part Seidel excess S_2 - m = 7*t - 4 vs cone bound 2*r + 1 = 6*t - 3:
-- statement:
--   Exact 3-part Seidel excess S_2 - m = 7*t - 4 vs cone bound 2*r + 1 = 6*t - 3:
--       3 * (7*t - 4) = 7 * (3*t - 2) + 2, and (7*t - 4) - (6*t - 3) = t - 1 > 0 for t >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.three_part_seidel_beats_cone` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L78-L85

theorem SignedSimplicialBrouwer.three_part_seidel_beats_cone (t : Int) (ht : 2 ≤ t) :
    let r := 3 * t - 2
    3 * (7 * t - 4) = 7 * r + 2 ∧ (7 * t - 4) > 2 * r + 1 := by sorry
