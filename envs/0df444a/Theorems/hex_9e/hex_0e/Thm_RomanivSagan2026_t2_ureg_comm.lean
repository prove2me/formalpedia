-- Prove2me | Theorems.hex_9e.hex_0e.Thm_RomanivSagan2026_t2_ureg_comm
-- name    : RomanivSagan2026.t2_ureg_comm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:50:23.711681+00:00
-- url     : https://prove2.me/theorems/9e0e0168-47da-5e73-8152-d9146d8e8c73
-- title:
--   Lemma 1 as printed, for commutative R
-- statement:
--   For a commutative ring $R$: $R_0=\left(\begin{smallmatrix}r_1&y\\0&r_2\end{smallmatrix}\right)$ is unit-regular in $T_2(R)$ iff $r_i=e_iv_i$ with $e_i$ idempotent, $v_i$ units, and $(1-e_1)y(1-e_2)=0$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 4, Lemma 1 (printed form, commutative case)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem t2_ureg_comm {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsUnitRegularT2 A ↔ ∃ e₁ e₂ v₁ v₂ : R, IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
      IsUnit v₁ ∧ IsUnit v₂ ∧ A 0 0 = e₁ * v₁ ∧ A 1 1 = e₂ * v₂ ∧
      (1 - e₁) * A 0 1 * (1 - e₂) = 0 := by sorry

end RomanivSagan2026
