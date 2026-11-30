-- Prove2me | Theorems.hex_ad.hex_3a.Thm_BN_extendByZeroT_configLred_eq_sum
-- name    : BN.extendByZeroT_configLred_eq_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:53.537402+00:00
-- url     : https://prove2.me/theorems/ad3a2913-5684-56f9-ba1f-5daa4987576d
-- title:
--   BN: extend By Zero T config Lred eq sum
-- statement:
--   The BN construction uses the extend By Zero T config Lred eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2265-L2273
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Schur.lean#L2265-L2273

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

theorem BN.extendByZeroT_configLred_eq_sum (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) =
      ∑ j, ∑ ℓ,
        (if j < ℓ then -(configLred s t ρ x hs hρ hγ j ℓ) else 0) •
          vecMulVec (e (idxY (k := k) j) - e (idxY ℓ))
            (e (idxY (k := k) j) - e (idxY ℓ)) := by sorry
