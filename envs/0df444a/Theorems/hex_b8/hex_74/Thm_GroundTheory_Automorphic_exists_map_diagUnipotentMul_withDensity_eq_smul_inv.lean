-- Prove2me | Theorems.hex_b8.hex_74.Thm_GroundTheory_Automorphic_exists_map_diagUnipotentMul_withDensity_eq_smul_inv
-- name    : GroundTheory.Automorphic.exists_map_diagUnipotentMul_withDensity_eq_smul_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:57.792076+00:00
-- url     : https://prove2.me/theorems/b8742974-c21d-537d-a319-4a9b2157f0f0
-- title:
--   Automorphic: exists map diag Unipotent Mul with Density eq smul inv
-- statement:
--   The Automorphic construction uses the exists map diag Unipotent Mul with Density eq smul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L243-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L243-L272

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

theorem GroundTheory.Automorphic.exists_map_diagUnipotentMul_withDensity_eq_smul_inv
    (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ map diagUnipotentMul ((μA.withDensity fun a =>
      (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)).prod μN) = c • μB.inv := by sorry
