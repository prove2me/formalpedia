-- Prove2me | Theorems.hex_7f.hex_7a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_largePairB_tangent
-- name    : HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePairB_tangent
-- status  : Proved
-- author  : @savarin
-- created : 2026-12-15T08:44:29.874956+00:00
-- url     : https://prove2.me/theorems/7f7a1691-355f-5ddd-8fe6-a28578e6828f
-- title:
--   largePairB_tangent
-- statement:
--   The unchanged pinned real-power lemma largePairB_tangent.
-- source:
--   Ezzeri Esa; source commit a44077beaa7eaa4529303f6802523f7c8b4b4755; source path HlawkaSchatten/AboveExponent/Comparison/LargePairBasicBounds.lean; Git blob 0f79bf38fa501764e0c82829f8752444f46b4699; source SHA-256 d6d735de79c98acdf2aa527bba77b38671eb2ead0667acd8349240169a437261; target Lean 4.33.1 / Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Original statement/data, namespace/import/public-name qualification only.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact
import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase

open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Concavity at one supplies the exact tangent bound on the complementary coordinate. -/
theorem HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.largePairB_tangent {p T : ℝ} (hp : 1 ≤ p) (hT : 0 < T) (hT1 : T < 1) :
    largePairB p T ≤ 1 - T ^ p / p := by sorry
