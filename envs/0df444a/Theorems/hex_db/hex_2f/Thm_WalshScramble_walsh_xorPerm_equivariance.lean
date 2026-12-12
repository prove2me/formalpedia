-- Prove2me | Theorems.hex_db.hex_2f.Thm_WalshScramble_walsh_xorPerm_equivariance
-- name    : WalshScramble.walsh_xorPerm_equivariance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:33:37.019154+00:00
-- url     : https://prove2.me/theorems/db2f73e2-5a59-5ec0-90d1-0a2ce6edf945
-- title:
--   Walsh xor Perm equivariance: Theorem 3.2(c): Exact Walsh-Hadamard Automorphism Equivariance
-- statement:
--   Theorem 3.2(c): Exact Walsh-Hadamard Automorphism Equivariance.
--       For every `τ < 2^k`, `L_k(j, Π_τ x) = χ_j(τ) * L_k(j, x)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `WalshScramble.walsh_xorPerm_equivariance` from `src/lean/WalshScrambleCore.lean` (`ARR-2026-0F6MXGVEAH9YJ8AT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Hyperplane Separators and Sub-Volume Collapse of Scramble Number and Screewidth on Hypercubes and Cartesian Powers", AIRR.SCIENCE record ARR-2026-0F6MXGVEAH9YJ8AT, https://airr.science/papers/ARR-2026-0F6MXGVEAH9YJ8AT/ (DOI: 10.5281/zenodo.24641733) — src/lean/WalshScrambleCore.lean#L576-L595

import Definitions.hex_20.hex_23.Def_WalshScrambleCore_9YJ8AT

open WalshScramble

theorem WalshScramble.walsh_xorPerm_equivariance (k j τ : Nat) (hτ : τ < 2 ^ k) (x : Nat → Bool) :
    walshForm k j (xorPerm τ x) = walshChar j τ * walshForm k j x := by sorry
