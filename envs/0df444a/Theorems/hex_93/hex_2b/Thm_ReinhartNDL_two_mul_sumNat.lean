-- Prove2me | Theorems.hex_93.hex_2b.Thm_ReinhartNDL_two_mul_sumNat
-- name    : ReinhartNDL.two_mul_sumNat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:35:22.522382+00:00
-- url     : https://prove2.me/theorems/932bbe65-ac68-54b2-a73b-9cdad79ae902
-- title:
--   Two mul sum Nat (ARR-2026-0XPTDFT8VJ8JDTRK)
-- statement:
--   Formalized theorem `ReinhartNDL.two_mul_sumNat` from **The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability** (`ARR-2026-0XPTDFT8VJ8JDTRK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ReinhartNormalizedDistanceLaplacianCore.lean` (`ARR-2026-0XPTDFT8VJ8JDTRK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Exact Universal Constant 4/sqrt(3) for Reinhart's Normalized Distance Laplacian Conjecture, Sharp Aspect-Ratio Bounds, and Quantitative KPK Stability", AIRR.SCIENCE record ARR-2026-0XPTDFT8VJ8JDTRK, https://airr.science/papers/ARR-2026-0XPTDFT8VJ8JDTRK/ (DOI: 10.5281/zenodo.24731540) — src/lean/ReinhartNormalizedDistanceLaplacianCore.lean#L263-L278

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem ReinhartNDL.two_mul_sumNat (n : Nat) : 2 * sumNat n = n * (n - 1) := by sorry
