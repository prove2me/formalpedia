-- Prove2me | Theorems.hex_d3.hex_af.Thm_P2M_BN_inv___isHermitian_e513902a1aa5
-- name    : P2M_BN_inv___isHermitian_e513902a1aa5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:32:27.971199+00:00
-- url     : https://prove2.me/theorems/d3afff8d-fa00-4cdf-ae5b-e61d8c7bb88c
-- title:
--   P2 M BN inv   is Hermitian e513902a1aa5: P2 M BN inv   is Hermitian e513902a1aa5
-- statement:
--   The P2 M BN inv   is Hermitian e513902a1aa5 construction uses the P2 M BN inv   is Hermitian e513902a1aa5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L260-L261
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L260-L261

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN_inv___isHermitian_e513902a1aa5 (hq : ∀ i, 0 < q i) : ((𝒜 t q)⁻¹).IsHermitian := by sorry

alias «BN».«inv_𝒜_isHermitian» := P2M_BN_inv___isHermitian_e513902a1aa5
