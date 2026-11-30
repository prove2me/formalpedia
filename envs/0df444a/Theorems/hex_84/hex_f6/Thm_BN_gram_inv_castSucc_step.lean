-- Prove2me | Theorems.hex_84.hex_f6.Thm_BN_gram_inv_castSucc_step
-- name    : BN.gram_inv_castSucc_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:08:48.978133+00:00
-- url     : https://prove2.me/theorems/84f6563f-ea9b-5d91-aeb6-01a4cc5a761e
-- title:
--   BN: gram inv cast Succ step
-- statement:
--   The BN construction uses the gram inv cast Succ step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1716-L1816
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L1716-L1816

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.gram_inv_castSucc_step {m : ℕ}
    (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hZ : Z.PosDef)
    (Pα Pβ : Fin (m + 1) → ℝ) :
    Pα ⬝ᵥ (Z⁻¹ *ᵥ Pβ) =
      (fun i : Fin m => Pα i.castSucc) ⬝ᵥ
          ((Z.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
            fun i : Fin m => Pβ i.castSucc) +
        (1 / schurComplementEntry Z Fin.castSucc (Fin.last m) (Fin.last m)) *
          (Pα (Fin.last m) -
            (fun i : Fin m => Pα i.castSucc) ⬝ᵥ
              ((Z.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
                fun i : Fin m => Z i.castSucc (Fin.last m))) *
          (Pβ (Fin.last m) -
            (fun i : Fin m => Pβ i.castSucc) ⬝ᵥ
              ((Z.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
                fun i : Fin m => Z i.castSucc (Fin.last m))) := by sorry
