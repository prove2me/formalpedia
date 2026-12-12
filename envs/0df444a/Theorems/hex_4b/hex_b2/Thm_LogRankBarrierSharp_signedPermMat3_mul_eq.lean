-- Prove2me | Theorems.hex_4b.hex_b2.Thm_LogRankBarrierSharp_signedPermMat3_mul_eq
-- name    : LogRankBarrierSharp.signedPermMat3_mul_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:50:07.477075+00:00
-- url     : https://prove2.me/theorems/4bb21d01-83fc-57c4-ac32-d727cd16d6f4
-- title:
--   Signed Perm Mat3 mul eq (ARR-2026-0SV99Q90YJ8E0S7E)
-- statement:
--   Formalized theorem `LogRankBarrierSharp.signedPermMat3_mul_eq` from **Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-Ratio Ranks** (`ARR-2026-0SV99Q90YJ8E0S7E`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/LogRankBarrierSharp.lean` (`ARR-2026-0SV99Q90YJ8E0S7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Rigorous Parameter-System Sharpness, Radical-Reduced Galois Rigidity, Complete Rank-2 Realization Spectrum, and Generalized c-Reciprocal Collapse for Conjugate-", AIRR.SCIENCE record ARR-2026-0SV99Q90YJ8E0S7E, https://airr.science/papers/ARR-2026-0SV99Q90YJ8E0S7E/ (DOI: 10.5281/zenodo.24731846) — lean/LogRankBarrierSharp.lean#L1151-L1161

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem LogRankBarrierSharp.signedPermMat3_mul_eq (p q : Nat × Nat × Nat) (s t : Int × Int × Int)
    (hp : p ∈ b3Perms) (hq : q ∈ b3Perms) :
    Mat3Int.mul (signedPermMat3 p s.1 s.2.1 s.2.2) (signedPermMat3 q t.1 t.2.1 t.2.2) =
    signedPermMat3 (permComp p q) (signComp p s t).1 (signComp p s t).2.1 (signComp p s t).2.2 := by sorry
