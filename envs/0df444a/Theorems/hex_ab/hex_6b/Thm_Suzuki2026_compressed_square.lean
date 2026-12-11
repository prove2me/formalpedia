-- Prove2me | Theorems.hex_ab.hex_6b.Thm_Suzuki2026_compressed_square
-- name    : Suzuki2026.compressed_square
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:59:49.392685+00:00
-- url     : https://prove2.me/theorems/ab6bb1db-19a9-5690-994b-3d50bb5fd24d
-- title:
--   Compressed square $(P_0D_iP_0)^2=(1-1/n)P_0$
-- statement:
--   For $n\ge1$ and every $i$: $(P_0D_iP_0)^2=(1-1/n)P_0$.
-- source:
--   T. Suzuki, Exact Rigidity of Optimal (n,n-1) Quantum Random Access Codes, arXiv:2612.05055v1 (2026), Section 2.3 and Appendix (compressed bit operator)

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib

namespace Suzuki2026

open Matrix

theorem compressed_square {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (P0 n * D i * P0 n) * (P0 n * D i * P0 n) = (1 - 1 / (n : ℂ)) • P0 n := by sorry

end Suzuki2026
