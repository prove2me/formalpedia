-- Prove2me | Theorems.hex_93.hex_63.Thm_LogRankBarrierSharp_biquadratic_minpoly_and_antirecip
-- name    : LogRankBarrierSharp.biquadratic_minpoly_and_antirecip
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:52:10.2139+00:00
-- url     : https://prove2.me/theorems/936303e7-6ec9-5207-b0fd-56a039f46e66
-- title:
--   Biquadratic minpoly and antirecip: **Theorem 4D (Zero-Choice `Z[√2, √3]` Biquadratic Minimal Polynomial & Anti-Reciprocity):**
-- statement:
--   **Theorem 4D (Zero-Choice `Z[√2, √3]` Biquadratic Minimal Polynomial & Anti-Reciprocity):**
--       Certifies in exact `Z[√2, √3]` arithmetic that the four Galois conjugates `(1 ± √2)(2 ± √3)`
--       are pairwise distinct, all vanish on `B_4(x) = x^4 - 8x^3 - 10x^2 + 8x + 1`, their pairwise
--       product satisfies `α_1 * α_2 = -1` (anti-reciprocity `c = -1`), and `x^4 B_4(-1/x) = +B_4(x)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LogRankBarrierSharp.biquadratic_minpoly_and_antirecip` from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1819-L1829

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.biquadratic_minpoly_and_antirecip :
    allDistinctBy Z23.eqBool biquadConjs = true ∧
    biquadConjs.all (fun z => Z23.eqBool (Z23.evalPoly polyB4 z) Z23.zero) = true ∧
    Z23.mul (Z23.mul ⟨1, 1, 0, 0⟩ ⟨2, 0, 1, 0⟩) (Z23.mul ⟨1, -1, 0, 0⟩ ⟨2, 0, -1, 0⟩) = ⟨-1, 0, 0, 0⟩ ∧
    ([0, 1, 2, 3, 4].all (fun i =>
      intEqBool (((-1 : Int) ^ i) * (polyB4.getD i 0)) (polyB4.getD (4 - i) 0))) = true := by sorry
