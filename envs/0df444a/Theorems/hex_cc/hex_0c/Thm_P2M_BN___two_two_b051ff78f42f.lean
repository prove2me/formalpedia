-- Prove2me | Theorems.hex_cc.hex_0c.Thm_P2M_BN___two_two_b051ff78f42f
-- name    : P2M_BN___two_two_b051ff78f42f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:10:06.179162+00:00
-- url     : https://prove2.me/theorems/cc0cfdaf-5286-500d-b538-a95edd1a504a
-- title:
--   P2 M BN   two two b051ff78f42f: P2 M BN   two two b051ff78f42f
-- statement:
--   The P2 M BN   two two b051ff78f42f construction uses the P2 M BN   two two b051ff78f42f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L73-L89
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Bilinear.lean#L73-L89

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

theorem P2M_BN___two_two_b051ff78f42f (γ : ℝ) (hq : ∀ i, 0 < q i) (hγ : 0 < γ) :
    𝒦 t q γ 2 2 = D2 t q / Δ t q := by sorry

alias «BN».«𝒦_two_two» := P2M_BN___two_two_b051ff78f42f
