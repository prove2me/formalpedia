-- Prove2me | Theorems.hex_4a.hex_cb.Thm_RomanivSagan2026_t2_ureg
-- name    : RomanivSagan2026.t2_ureg
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:50:13.004803+00:00
-- url     : https://prove2.me/theorems/4acb482e-87fd-5b43-85fb-b6023fbae98d
-- title:
--   Lemma 1, corrected: unit-regular elements of T_2(R)
-- statement:
--   For any ring $R$ and $R_0=\left(\begin{smallmatrix}r_1&y\\0&r_2\end{smallmatrix}\right)\in T_2(R)$: $R_0$ is unit-regular in $T_2(R)$ iff $r_1,r_2$ are unit-regular in $R$ and $y\in r_1R+Rr_2$. This replaces the printed condition $(1-e_1)y(1-e_2)=0$, which fails for noncommutative $R$ (see lemma41_printed_fails).
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 4, Lemma 1 (corrected)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem t2_ureg {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsUnitRegularT2 A ↔ IsUnitRegular (A 0 0) ∧ IsUnitRegular (A 1 1) ∧
      ∃ s t : R, A 0 1 = A 0 0 * s + t * A 1 1 := by sorry

end RomanivSagan2026
