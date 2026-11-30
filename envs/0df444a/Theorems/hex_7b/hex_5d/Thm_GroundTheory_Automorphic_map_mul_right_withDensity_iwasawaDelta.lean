-- Prove2me | Theorems.hex_7b.hex_5d.Thm_GroundTheory_Automorphic_map_mul_right_withDensity_iwasawaDelta
-- name    : GroundTheory.Automorphic.map_mul_right_withDensity_iwasawaDelta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:42:51.242448+00:00
-- url     : https://prove2.me/theorems/7b5d4488-b2cf-5a3d-9dbd-fd3f4f94be1e
-- title:
--   Automorphic: map mul right with Density iwasawa Delta
-- statement:
--   The Automorphic construction uses the map mul right with Density iwasawa Delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L103-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L103-L129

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
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]

theorem GroundTheory.Automorphic.map_mul_right_withDensity_iwasawaDelta (μ : Measure (diagPosSubgroup n 𝕜))
    [μ.IsHaarMeasure] (a' : diagPosSubgroup n 𝕜) :
    map (· * a') (μ.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)) =
      (iwasawaDelta ((a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞) •
        μ.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) := by sorry
