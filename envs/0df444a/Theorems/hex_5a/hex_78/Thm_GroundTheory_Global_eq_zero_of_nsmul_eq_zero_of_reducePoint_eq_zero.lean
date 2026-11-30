-- Prove2me | Theorems.hex_5a.hex_78.Thm_GroundTheory_Global_eq_zero_of_nsmul_eq_zero_of_reducePoint_eq_zero
-- name    : GroundTheory.Global.eq_zero_of_nsmul_eq_zero_of_reducePoint_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:40.27487+00:00
-- url     : https://prove2.me/theorems/5a785f98-2887-53cd-a776-54a4cec36dad
-- title:
--   Global: eq zero of nsmul eq zero of reduce Point eq zero
-- statement:
--   The Global construction uses the eq zero of nsmul eq zero of reduce Point eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L120-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L120-L127

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [W.IsElliptic] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]

theorem GroundTheory.Global.eq_zero_of_nsmul_eq_zero_of_reducePoint_eq_zero {n : ℕ}
    (hn : (n : ResidueField 𝒪) ≠ 0) {P : (curveK K W).Point} (hnP : n • P = 0)
    (hP : reducePoint K W P = 0) : P = 0 := by sorry
