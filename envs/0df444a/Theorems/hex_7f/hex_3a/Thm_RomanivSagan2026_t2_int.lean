-- Prove2me | Theorems.hex_7f.hex_3a.Thm_RomanivSagan2026_t2_int
-- name    : RomanivSagan2026.t2_int
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:52:31.265928+00:00
-- url     : https://prove2.me/theorems/7f3af7f2-706b-564c-a268-b2d2c60d015e
-- title:
--   Corollary 2(2): examples in T_2(Z)
-- statement:
--   In $T_2(\mathbb Z)$: $\left(\begin{smallmatrix}1&b\\0&-2\end{smallmatrix}\right)$ is in $\mathrm{SClear}_{ur}$ iff $3\mid b$; $A_6=\left(\begin{smallmatrix}1&1\\0&-2\end{smallmatrix}\right)$ is clear but not in $\mathrm{SClear}_{ur}$; $A_5=\left(\begin{smallmatrix}1&3\\0&-2\end{smallmatrix}\right)\in\mathrm{SClear}_{sr}$ is neither clean nor 2-good in $T_2(\mathbb Z)$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 4, Corollary 2(2)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem t2_int :
    (∀ b : ℤ, IsSClearURT2 !![1, b; 0, -2] ↔ 3 ∣ b) ∧
    IsClearT2 !![(1 : ℤ), 1; 0, -2] ∧ ¬ IsSClearURT2 !![(1 : ℤ), 1; 0, -2] ∧
    IsSClearSRT2 !![(1 : ℤ), 3; 0, -2] ∧
    (¬ ∃ E U : Matrix (Fin 2) (Fin 2) ℤ, IsUpper E ∧ E * E = E ∧ IsUnitT2 U ∧
      !![(1 : ℤ), 3; 0, -2] = E + U) ∧
    (¬ ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, IsUnitT2 U ∧ IsUnitT2 V ∧
      !![(1 : ℤ), 3; 0, -2] = U + V) := by sorry

end RomanivSagan2026
