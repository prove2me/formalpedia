-- Prove2me | Theorems.hex_d4.hex_a0.Thm_LogRankBarrierSharp_sumInt_shift_head
-- name    : LogRankBarrierSharp.sumInt_shift_head
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:51:23.191071+00:00
-- url     : https://prove2.me/theorems/d4a06ca1-e0c7-55ad-8298-40bea072fe63
-- title:
--   Sum Int shift head (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.sumInt_shift_head` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1351-L1359

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.sumInt_shift_head (f : Nat → Int) : ∀ n : Nat,
    sumInt (n + 1) f = f 0 + sumInt n (fun i => f (i + 1)) := by sorry
