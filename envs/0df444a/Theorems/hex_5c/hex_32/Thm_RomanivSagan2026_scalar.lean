-- Prove2me | Theorems.hex_5c.hex_32.Thm_RomanivSagan2026_scalar
-- name    : RomanivSagan2026.scalar
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:51:06.568497+00:00
-- url     : https://prove2.me/theorems/5c3272d0-2a25-5acf-914f-1e3a367f7f11
-- title:
--   Theorem 5(2): scalar matrices are strongly 2-good
-- statement:
--   For every commutative ring $R$, $c\in R$ and $n\ge2$, $cI_n$ is a sum of two commuting invertible matrices, hence in $\mathrm{SClear}_{sr}(M_n(R))$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 5, Theorem 5(2)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem scalar {R : Type*} [CommRing R] (c : R) (n : ℕ) (hn : 2 ≤ n) :
    IsStrongly2Good (c • (1 : Matrix (Fin n) (Fin n) R)) ∧
    IsSClearSR (c • (1 : Matrix (Fin n) (Fin n) R)) := by sorry

end RomanivSagan2026
