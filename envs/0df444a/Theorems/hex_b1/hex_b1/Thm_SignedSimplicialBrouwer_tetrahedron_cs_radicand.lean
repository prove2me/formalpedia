-- Prove2me | Theorems.hex_b1.hex_b1.Thm_SignedSimplicialBrouwer_tetrahedron_cs_radicand
-- name    : SignedSimplicialBrouwer.tetrahedron_cs_radicand
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:53:40.349557+00:00
-- url     : https://prove2.me/theorems/b1b1b5e0-133a-50d7-9639-eaa18c368560
-- title:
--   Tetrahedron cs radicand: Exact saturation check on partial Delta^3 (r = 2, m = 4, k = 2):
-- statement:
--   Exact saturation check on partial Delta^3 (r = 2, m = 4, k = 2):
--       k*(m - k)*(m - 1) = 2 * 2 * 3 = 12, giving S_2 = 6 + 2*sqrt(3), S_2 - 4 = 2 + 2*sqrt(3).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SignedSimplicialBrouwer.tetrahedron_cs_radicand` from `lean/SignedSimplicialBrouwer.lean` (`ARR-2026-3W51NF37VT99BBXD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Higher-Dimensional Signed and Hermitian Simplicial Brouwer Chasm: Universal Ridge-Degree-2 Realization, Bush-Hadamard Blowups, and Linear-Hypergraph Spectra", AIRR.SCIENCE record ARR-2026-3W51NF37VT99BBXD, https://airr.science/papers/ARR-2026-3W51NF37VT99BBXD/ â€” lean/SignedSimplicialBrouwer.lean#L54-L58

theorem SignedSimplicialBrouwer.tetrahedron_cs_radicand :
    2 * (4 - 2) * (4 - 1) = 12 := by sorry
