-- Prove2me | Theorems.hex_c4.hex_53.Thm_condition_of_mul_exp_le
-- name    : condition_of_mul_exp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T08:35:51.796639+00:00
-- url     : https://prove2.me/theorems/c4537580-fe8e-4cb3-a5de-ab316a072597
-- title:
--   condition of mul exp le: condition of mul exp le
-- statement:
--   The condition of mul exp le construction uses the condition of mul exp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/Existence.lean#L221-L241
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/Existence.lean#L221-L241

import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.NNRat.Floor
import Mathlib.Tactic.Rify
import Definitions.hex_6b.hex_30.Def_Polychromatic_Colouring
import Definitions.hex_e3.hex_11.Def_Polychromatic_Compactness
import Definitions.hex_77.hex_49.Def_Polychromatic_LocalLemma
import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
set_option autoImplicit true
open Finset
open Pointwise
variable {G : Type*} [AddCommGroup G]
open MeasureTheory ProbabilityTheory
open Real

theorem condition_of_mul_exp_le {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hm : m ^ 2 * k * Real.exp (-m / k + 1) ≤ 1) :
    polychromColouringBound k m := by sorry
