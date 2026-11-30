-- Prove2me | Theorems.hex_a0.hex_2f.Thm_P2M_BN_config__eq_schur_f937c5bdf52f
-- name    : P2M_BN_config__eq_schur_f937c5bdf52f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:45:09.416566+00:00
-- url     : https://prove2.me/theorems/a02f8c78-b28c-56cd-ab94-f46dd17f561d
-- title:
--   P2 M BN config  eq schur f937c5bdf52f: P2 M BN config  eq schur f937c5bdf52f
-- statement:
--   The P2 M BN config  eq schur f937c5bdf52f construction uses the P2 M BN config  eq schur f937c5bdf52f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L855-L884
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L855-L884

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem P2M_BN_config__eq_schur_f937c5bdf52f (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j) :
    configσ s - s ⬝ᵥ (diagonal fun i => s i * configD t ρ x i)⁻¹ *ᵥ s =
      configγ s t ρ x := by sorry

alias «BN».«configγ_eq_schur» := P2M_BN_config__eq_schur_f937c5bdf52f
