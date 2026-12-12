-- Prove2me | Theorems.hex_70.hex_87.Thm_LogRankBarrierSharp_b3_signComp_mem
-- name    : LogRankBarrierSharp.b3_signComp_mem
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:53:20.431323+00:00
-- url     : https://prove2.me/theorems/7087f7e6-91d0-5237-93a4-0f085cbd7399
-- title:
--   B3 sign Comp mem (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.b3_signComp_mem` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1222-L1228

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.b3_signComp_mem {p : Nat × Nat × Nat} {s t : Int × Int × Int}
    (_hp : p ∈ b3Perms) (hs : s ∈ b3Signs) (ht : t ∈ b3Signs) : signComp p s t ∈ b3Signs := by sorry
