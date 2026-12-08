-- Prove2me | Theorems.hex_4f.hex_b4.Thm_GraphProductCore_blowup_closed_mult
-- name    : GraphProductCore.blowup_closed_mult
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T12:14:25.758967+00:00
-- url     : https://prove2.me/theorems/4fb47faa-3bd6-5d53-9ef7-b5ee3f7eb2d9
-- title:
--   Blowup closed mult: 6. Closed-form blow-up SNF multiplicity conservation (n >= 1, m >= 2):
-- statement:
--   6. Closed-form blow-up SNF multiplicity conservation (n >= 1, m >= 2):
--       (n - 1) + 1 + n*(m - 2) + (n - 1) + 1 = n*m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GraphProductCore.blowup_closed_mult` from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L53-L58

theorem GraphProductCore.blowup_closed_mult (n m : Nat) (hn : 1 ≤ n) (hm : 2 ≤ m) :
    (n - 1) + 1 + n * (m - 2) + (n - 1) + 1 = n * m := by sorry
