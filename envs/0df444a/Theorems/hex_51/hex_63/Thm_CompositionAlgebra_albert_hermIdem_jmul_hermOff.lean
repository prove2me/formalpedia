-- Prove2me | Theorems.hex_51.hex_63.Thm_CompositionAlgebra_albert_hermIdem_jmul_hermOff
-- name    : CompositionAlgebra.albert_hermIdem_jmul_hermOff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:47:26.838471+00:00
-- url     : https://prove2.me/theorems/51635a7f-e6fe-5542-a47d-71722ec62763
-- title:
--   Composition Algebra: albert herm Idem jmul herm Off
-- statement:
--   Every octonion gives an off-diagonal element of `H_3(𝕆)` in the `(0, 1)` block, and `p₀` acts
--   on it by `½`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L502-L505
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Composition/HermMat.lean#L502-L505

import Definitions.hex_45.hex_55.Def_CompositionAlgebras_Composition_Classification
import Definitions.hex_33.hex_9b.Def_CompositionAlgebras_Composition_HermMat
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
universe u v w
open CompositionAlgebra
open scoped Quaternion

theorem CompositionAlgebra.albert_hermIdem_jmul_hermOff (x : Octonion) :
    jmul (hermIdem (0 : Fin 3)) (hermOff (show (0 : Fin 3) ≠ 1 by decide) x)
      = (2 : ℝ)⁻¹ • hermOff (show (0 : Fin 3) ≠ 1 by decide) x := by sorry
