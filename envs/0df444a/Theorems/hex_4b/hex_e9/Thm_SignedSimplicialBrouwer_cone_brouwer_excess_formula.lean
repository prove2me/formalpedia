-- Prove2me | Theorems.hex_4b.hex_e9.Thm_SignedSimplicialBrouwer_cone_brouwer_excess_formula
-- name    : SignedSimplicialBrouwer.cone_brouwer_excess_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:53:11.20238+00:00
-- url     : https://prove2.me/theorems/4be991e2-ea08-5f44-8575-b8ead7274a92
-- title:
--   Cone brouwer excess formula: Exact formula for the (r-1)-fold cone Brouwer excess:
-- statement:
--   Exact formula for the (r-1)-fold cone Brouwer excess:
--       2 * (C(k+1, 2) + (r - 1)*k) = k*(k + 2*r - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.cone_brouwer_excess_formula` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L17-L21

theorem SignedSimplicialBrouwer.cone_brouwer_excess_formula (r k : Int) :
    k * (k + 1) + 2 * (r - 1) * k = k * (k + 2 * r - 1) := by sorry
