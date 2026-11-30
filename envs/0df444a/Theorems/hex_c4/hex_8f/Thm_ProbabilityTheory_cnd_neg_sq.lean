-- Prove2me | Theorems.hex_c4.hex_8f.Thm_ProbabilityTheory_cnd_neg_sq
-- name    : ProbabilityTheory.cnd_neg_sq
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-31T10:54:37.515493+00:00
-- url     : https://prove2.me/theorems/c48ff378-08d3-4d21-8e42-425877f9a965
-- title:
--   LeanLevy: ProbabilityTheory.cnd_neg_sq
-- statement:
--   The negative square `ξ ↦ -ξ²` is conditionally negative definite: the cross term Exact extracted Lean theorem type; proof pending Prove2Me verification. Bochner source-module import replaced by its exact public theorem interface; that theorem's proof remains open.
-- source:
--   https://github.com/slink/LeanLevy/blob/7e73fd9b23ad52956ec2756a815889a783131ce4/LeanLevy/Levy/LevyKhintchineProof.lean#L385

import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_c9.hex_ff.Def_LeanLevy_Probability_Characteristic
import Definitions.hex_ea.hex_a2.Def_LeanLevy_Levy_CharacteristicExponent
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

theorem ProbabilityTheory.cnd_neg_sq : ProbabilityTheory.IsConditionallyNegativeDefinite fun ξ =>
  @Neg.neg Complex Complex.instNeg
    (@HPow.hPow Complex Nat Complex
      (@instHPow Complex Nat
        (@NPow.toPow Complex (@Monoid.toNPow Complex (@Semiring.toMonoid Complex Complex.instSemiring))))
      (↑ξ) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) := by sorry
