-- Prove2me | Theorems.hex_88.hex_c9.Thm_BN_MX_snoc_y_eq_gram_add_diag
-- name    : BN.MX_snoc_y_eq_gram_add_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:04:58.157919+00:00
-- url     : https://prove2.me/theorems/88c9a123-8d4c-5080-a05c-167f8a279229
-- title:
--   BN: MX snoc y eq gram add diag
-- statement:
--   The `y`-row numerator minor is the Gram/coupling block plus the `I`-diagonal.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L597-L635
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L597-L635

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

theorem BN.MX_snoc_y_eq_gram_add_diag (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {jidx : Fin k} {ℓ : Fin p}
    (hj : jidx ∉ Set.range e) :
    (M (Xconfig s t ρ x)).submatrix (elimRowY e ℓ) (idxZ (p := p) ∘ elimSnoc e jidx) =
      elimGramZY s t (ρ ℓ) (x ℓ) e jidx +
        diagonal (elimIDiag s (configD t ρ x) e) := by sorry
