-- Prove2me | Theorems.hex_b0.hex_34.Thm_SignedSimplicialBrouwer_bush_d1_threshold
-- name    : SignedSimplicialBrouwer.bush_d1_threshold
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:54:44.228716+00:00
-- url     : https://prove2.me/theorems/b034738d-461d-50a2-bd48-894d7e530550
-- title:
--   Bush d1 threshold: Exact d = 1 (W_4, q = 2, k_1 = 3) threshold: beats cone bound 3*r + 3 iff r >= 5 (i.e. t >= 2, r = 6)!
-- statement:
--   Exact d = 1 (W_4, q = 2, k_1 = 3) threshold: beats cone bound 3*r + 3 iff r >= 5 (i.e. t >= 2, r = 6)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.bush_d1_threshold` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L142-L146

theorem SignedSimplicialBrouwer.bush_d1_threshold (t : Int) (ht : 2 ≤ t) :
    let r := 4 * t - 2
    4 * (2 - 1) * (r + 2) > 2 * (2 + 1) * (2 * 2 + 2 - 2) := by sorry
