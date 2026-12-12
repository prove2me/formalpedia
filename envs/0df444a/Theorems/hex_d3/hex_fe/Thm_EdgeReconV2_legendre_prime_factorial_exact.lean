-- Prove2me | Theorems.hex_d3.hex_fe.Thm_EdgeReconV2_legendre_prime_factorial_exact
-- name    : EdgeReconV2.legendre_prime_factorial_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:25:07.370461+00:00
-- url     : https://prove2.me/theorems/d3fe6cd4-9dd8-5963-a4db-cf04d7264975
-- title:
--   Legendre prime factorial exact: Theorem 13 (Pillar 4 — Repaired Proposition 1): Exact Prime Legendre p-adic Valuation!
-- statement:
--   Theorem 13 (Pillar 4 — Repaired Proposition 1): Exact Prime Legendre p-adic Valuation!
--       For EVERY prime `p`, EVERY `R : Nat`, and EVERY depth `s : Nat` with `R < p^s`:
--       `padicVal p (fact R) = legendreSum p s R`, i.e., `p^(legendreSum p s R) ∣ R!` and
--       `¬ (p^(legendreSum p s R + 1) ∣ R!)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EdgeReconV2.legendre_prime_factorial_exact` from `src/lean/EdgeReconV2.lean` (`ARR-2026-01PYB3Q92196PV85`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Standalone Lean 4 Mechanization of Kelly's Edge Lemma, Lovasz's 1972 Edge Reconstruction Theorem, Formal n=4 Threshold Sharpness, and Exact Prime Legendre Valua", AIRR.SCIENCE record ARR-2026-01PYB3Q92196PV85, https://airr.science/papers/ARR-2026-01PYB3Q92196PV85/ (DOI: 10.5281/zenodo.24646463) — src/lean/EdgeReconV2.lean#L1925-L1953

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem EdgeReconV2.legendre_prime_factorial_exact {p : Nat} (hp : IsPrime p) (s R : Nat) (hs : R < p ^ s) :
    padicVal p hp.1 (fact R) = legendreSum p s R ∧
    p ^ (legendreSum p s R) ∣ fact R ∧
    ¬ (p ^ (legendreSum p s R + 1) ∣ fact R) := by sorry
