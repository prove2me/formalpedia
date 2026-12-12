-- Prove2me | Theorems.hex_c7.hex_b8.Thm_LogRankBarrierSharp_signApply_pm1
-- name    : LogRankBarrierSharp.signApply_pm1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:52:44.911452+00:00
-- url     : https://prove2.me/theorems/c7b89fd5-ccc5-59fc-a988-07cfc0e7c402
-- title:
--   Sign Apply pm1 (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.signApply_pm1` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1204-L1213

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.signApply_pm1 {t : Int × Int × Int} (ht : t ∈ b3Signs) (i : Nat) :
    signApply t i = 1 ∨ signApply t i = -1 := by sorry
