-- Prove2me | Theorems.hex_4a.hex_ca.Thm_le_mBound
-- name    : le_mBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T08:37:53.290805+00:00
-- url     : https://prove2.me/theorems/4acab9f7-14b2-4b19-9f8d-c013cb629f8e
-- title:
--   le m Bound: le m Bound
-- statement:
--   The le m Bound construction uses the le m Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/Existence.lean#L344-L347
-- source:
--   https://github.com/b-mehta/Polychromatic/blob/418967fa27405f92343e1e1c98c268793d90f914/Polychromatic/Existence.lean#L344-L347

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

theorem le_mBound {k : ℕ} : 3 * k * log k ≤ mBound k := by sorry
