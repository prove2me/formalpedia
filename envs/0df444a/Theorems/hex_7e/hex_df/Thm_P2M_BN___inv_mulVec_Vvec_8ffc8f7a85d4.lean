-- Prove2me | Theorems.hex_7e.hex_df.Thm_P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4
-- name    : P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:09:59.270055+00:00
-- url     : https://prove2.me/theorems/7edf610f-c163-5ec9-9f79-09d335a63146
-- title:
--   P2 M BN   inv mul Vec Vvec 8ffc8f7a85d4: P2 M BN   inv mul Vec Vvec 8ffc8f7a85d4
-- statement:
--   The P2 M BN   inv mul Vec Vvec 8ffc8f7a85d4 construction uses the P2 M BN   inv mul Vec Vvec 8ffc8f7a85d4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L230-L233
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L230-L233

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4 (hq : ∀ i, 0 < q i) :
    (𝒜 t q)⁻¹ *ᵥ Vvec t q = Pi.single 0 1 := by sorry

alias «BN».«𝒜_inv_mulVec_Vvec» := P2M_BN___inv_mulVec_Vvec_8ffc8f7a85d4
