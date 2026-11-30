-- Prove2me | Theorems.hex_57.hex_f8.Thm_GroundTheory_Automorphic_isMulRightInvariant_map_diagUnipotentMul_withDensity
-- name    : GroundTheory.Automorphic.isMulRightInvariant_map_diagUnipotentMul_withDensity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:43:05.664356+00:00
-- url     : https://prove2.me/theorems/57f80b6c-088f-5f4b-8006-a2dab850381a
-- title:
--   Automorphic: is Mul Right Invariant map diag Unipotent Mul with Density
-- statement:
--   The Automorphic construction uses the is Mul Right Invariant map diag Unipotent Mul with Density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L212-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L212-L241

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]

theorem GroundTheory.Automorphic.isMulRightInvariant_map_diagUnipotentMul_withDensity
    (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure] :
    (map diagUnipotentMul ((μA.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)).prod
      μN)).IsMulRightInvariant := by sorry
