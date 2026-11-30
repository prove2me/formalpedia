-- Prove2me | Theorems.hex_5e.hex_d8.Thm_BN_MX_snoc_z_eq_gram_add_diag
-- name    : BN.MX_snoc_z_eq_gram_add_diag
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T02:00:11.170058+00:00
-- url     : https://prove2.me/theorems/5ed894c8-838c-5fd5-8b3b-22da262d7508
-- title:
--   BN: MX snoc z eq gram add diag
-- statement:
--   The `z`-`z` numerator minor is the Gram block plus the `I`-diagonal
--   (and the unexpanded last diagonal if `α = j`).
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L516-L536
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L516-L536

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

theorem BN.MX_snoc_z_eq_gram_add_diag (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {αidx jidx : Fin k}
    (hα : αidx ∉ Set.range e) (hj : jidx ∉ Set.range e) :
    (M (Xconfig s t ρ x)).submatrix
        (idxZ (p := p) ∘ elimSnoc e αidx) (idxZ (p := p) ∘ elimSnoc e jidx) =
      elimGramZZ s t e αidx jidx +
        diagonal (elimIDiag s (configD t ρ x) e) +
          diagonal (elimLastDiag s (configD t ρ x) αidx jidx) := by sorry
