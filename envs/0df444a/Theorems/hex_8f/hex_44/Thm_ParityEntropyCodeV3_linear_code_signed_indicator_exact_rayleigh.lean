-- Prove2me | Theorems.hex_8f.hex_44.Thm_ParityEntropyCodeV3_linear_code_signed_indicator_exact_rayleigh
-- name    : ParityEntropyCodeV3.linear_code_signed_indicator_exact_rayleigh
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:54:52.804313+00:00
-- url     : https://prove2.me/theorems/8f44e8da-e876-5bc8-a48c-2ed703d3d149
-- title:
--   Linear code signed indicator exact rayleigh: (3.2) Non-circular microscopic 2^n-state linear-code signed-subcode theorem:
-- statement:
--   (3.2) Non-circular microscopic 2^n-state linear-code signed-subcode theorem:
--       For ANY code C subset {0, ..., 2^n - 1} (predicate `inC`), any subcode C_0 subset C (`inC0`),
--       satisfying:
--         - `hsub`  : C_0 subset C;
--         - `hdist` : d(C) >= 2 (for every x in C and i < n, x ^^^ 2^i not in C);
--         - `hbal`  : balanced subcode sum_{x < 2^n} g(x) = 0 where g = 1_{C_0} - 1_{C \ C_0};
--       and any positive rates rho, total rate R = sum_{i < n} rho(i) > 0, t = p/q (0 < p < q), pow2r >= 2:
--       Proves DIRECTLY over all 2^n states and all n coordinates:
--         (i)   Microscopic mean-zero: sum_{x < 2^n} w(x) * g(x) = 0;
--         (ii)  Microscopic variance:  Var_micro(g) = W * |C| where W = (q - p) + p * pow2r;
--         (iii) Exact flip-pair denominator: every codeword edge {c, c ^^^ 2^i} has w(c) + w(c ^^^ 2^i) = D;
--         (iv)  Microscopic Dirichlet form: microCodeDir2 = 2 * R * (q - p) * Var_micro(g),
--               cancelling W * |C| identically so E(g, g) / Var(g) = R*(q - p) / D < R*(q - p) / (p * pow2r),
--               and D = 2*q when pow2r = 2 (r = 1 single-parity reduction).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ParityEntropyCodeV3.linear_code_signed_indicator_exact_rayleigh` from `src/lean/ParityEntropyCodeV3.lean` (`ARR-2026-5HRC3PS9HZ9WDAA5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Spectral, Entropic, and Linear-Code Tensorization Theory for Parity-Perturbed Boolean Laws: Strict Entropy-LSI Separation and Marginal Obstructions", AIRR.SCIENCE record ARR-2026-5HRC3PS9HZ9WDAA5, https://airr.science/papers/ARR-2026-5HRC3PS9HZ9WDAA5/ (DOI: 10.5281/zenodo.24659604) — src/lean/ParityEntropyCodeV3.lean#L803-L936

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem ParityEntropyCodeV3.linear_code_signed_indicator_exact_rayleigh
    (n : Nat) (rho : Nat -> Int) (q p pow2r : Int) (inC inC0 : Nat -> Bool)
    (hsub : ∀ x, x < 2 ^ n -> inC0 x = true -> inC x = true)
    (hdist : ∀ x i, x < 2 ^ n -> i < n -> inC x = true -> inC (x ^^^ (1 <<< i)) = false)
    (hbal : sumRange (2 ^ n) (fun x => signedSubcodeInd inC inC0 x) = 0)
    (hR : 0 < totalRateSum rho n) (hp0 : 0 < p) (hpq : p < q) (hpow : 2 ≤ pow2r) :
    let W := (q - p) + p * pow2r
    let D := 2 * (q - p) + p * pow2r
    let R := totalRateSum rho n
    let cardC := sumRange (2 ^ n) (fun x => if inC x then 1 else 0)
    let microMean := sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x)
    let microVar := sumRange (2 ^ n) (fun x =>
      codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x))
    let microDir2 := microCodeDir2Prefix n rho q p pow2r inC inC0 n
    (0 < W) ∧ (0 < D) ∧
    (microMean = 0) ∧
    (microVar = W * cardC) ∧
    (∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) = D) ∧
    (microDir2 = 2 * R * (q - p) * microVar) ∧
    ((R * (q - p)) * (p * pow2r) < (R * (q - p)) * D) ∧
    (pow2r = 2 -> D = 2 * q) := by sorry
