-- Prove2me | Theorems.hex_61.hex_e3.Thm_RomanivSagan2026_sylvester
-- name    : RomanivSagan2026.sylvester
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-05T01:52:20.622745+00:00
-- url     : https://prove2.me/theorems/61e34f0a-1a77-5886-a581-a9915128ff34
-- title:
--   Theorem 4, corrected: the Sylvester criterion for SClear_ur(T_2(R))
-- statement:
--   For any ring $R$, $A=\left(\begin{smallmatrix}a&b\\0&d\end{smallmatrix}\right)$ is in $\mathrm{SClear}_{ur}(T_2(R))$ iff there are commuting decompositions $a=r_1+u_1$, $d=r_2+u_2$ ($r_i$ unit-regular, $u_i$ units, $r_iu_i=u_ir_i$) and $y\in r_1R+Rr_2$ with $ay-yd=r_1b-br_2$.
-- source:
--   O. Romaniv, A. Sagan, Strongly clear rings and strongly clear matrices over local rings and integral domains, arXiv:2612.05413v1 (2026), Section 4, Theorem 4 (with Lemma 1 corrected)

import Definitions.hex_35.hex_2f.Def_RomanivSagan2026_Defs
import Mathlib

namespace RomanivSagan2026

open Matrix

theorem sylvester {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) (hA : IsUpper A) :
    IsSClearURT2 A ↔
      ∃ r₁ u₁ r₂ u₂ y s t : R, IsUnitRegular r₁ ∧ IsUnitRegular r₂ ∧ IsUnit u₁ ∧ IsUnit u₂ ∧
        A 0 0 = r₁ + u₁ ∧ A 1 1 = r₂ + u₂ ∧ r₁ * u₁ = u₁ * r₁ ∧ r₂ * u₂ = u₂ * r₂ ∧
        y = r₁ * s + t * r₂ ∧ A 0 0 * y - y * A 1 1 = r₁ * A 0 1 - A 0 1 * r₂ := by sorry

end RomanivSagan2026
