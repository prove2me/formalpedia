-- Prove2me | Theorems.hex_bb.hex_3d.Thm_BN_elimSnoc_monotone
-- name    : BN.elimSnoc_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:53:08.866989+00:00
-- url     : https://prove2.me/theorems/bb3dc8eb-9eee-516f-936e-1d1a57c173ce
-- title:
--   BN: elim Snoc monotone
-- statement:
--   The BN construction uses the elim Snoc monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L851-L867
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L851-L867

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
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset

theorem BN.elimSnoc_monotone {m : ℕ} {e : Fin m → Fin k} (he : Monotone e)
    {z : Fin k} (hz : ∀ i, e i ≤ z) : Monotone (elimSnoc e z) := by sorry
