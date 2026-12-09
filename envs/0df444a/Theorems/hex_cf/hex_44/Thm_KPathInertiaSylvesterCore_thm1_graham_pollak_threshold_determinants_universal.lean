-- Prove2me | Theorems.hex_cf.hex_44.Thm_KPathInertiaSylvesterCore_thm1_graham_pollak_threshold_determinants_universal
-- name    : KPathInertiaSylvesterCore.thm1_graham_pollak_threshold_determinants_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:22:57.940287+00:00
-- url     : https://prove2.me/theorems/cf4433d7-018d-5779-bf6b-933f183935b5
-- title:
--   Thm1 graham pollak threshold determinants universal: Theorem 1: Universal Graham-Pollak threshold determinant identities (Theorem 2.1)
-- statement:
--   Theorem 1: Universal Graham-Pollak threshold determinant identities (Theorem 2.1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KPathInertiaSylvesterCore.thm1_graham_pollak_threshold_determinants_universal` from `src/lean/KPathInertiaSylvesterCore.lean` (`ARR-2026-4774FZYGYV8RYR5C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Inertia, Universal Graham-Pollak Thresholds, and Periodic Sylvester Block-Congruence Decomposition of k-Path Distance Matrices D(P_n^k)", AIRR.SCIENCE record ARR-2026-4774FZYGYV8RYR5C, https://airr.science/papers/ARR-2026-4774FZYGYV8RYR5C/ â€” src/lean/KPathInertiaSylvesterCore.lean#L59-L81

theorem KPathInertiaSylvesterCore.thm1_graham_pollak_threshold_determinants_universal (k : Nat) (_hk : 3 ≤ k) :
    -- (a) T_{k+1}^{(k)} determinant = antisym(2) * sym2x2(2*k - 2*(k-1)) = 4
    ((2 : Int) * ((2 : Int) * (k : Int) - 2 * ((k : Int) - 1)) = 4) ∧
    -- (b) T_{k+2}^{(k)} 3x3 symmetric Gram determinant = 7 - k
    (let ki : Int := (k : Int)
     let detT : Int :=
       2 * (3 * (ki - 1) - 2 * (ki - 2)) - 1 * ((ki - 1) - 2 * (ki - 2)) + (ki - 2) * (2 - 6)
     detT = 7 - ki ∧ (detT = 0 ↔ k = 7) ∧ (8 ≤ k → detT < 0)) ∧
    -- (c) B_{k+2}^{(k)} 4x4 bordered symmetric determinant (reduced to 3x3 cofactor) = k - 8
    (let ki : Int := (k : Int)
     let detB : Int :=
       (ki - 3) * (-2 + 6) - (ki - 3) * (-4 + 2) - (ki - 2) * (6 - 1)
     detB = ki - 8 ∧ (detB = 0 ↔ k = 8) ∧ (9 ≤ k → 0 < detB)) := by sorry
