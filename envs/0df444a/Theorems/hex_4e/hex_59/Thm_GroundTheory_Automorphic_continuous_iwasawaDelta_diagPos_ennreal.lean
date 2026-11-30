-- Prove2me | Theorems.hex_4e.hex_59.Thm_GroundTheory_Automorphic_continuous_iwasawaDelta_diagPos_ennreal
-- name    : GroundTheory.Automorphic.continuous_iwasawaDelta_diagPos_ennreal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:43:16.945236+00:00
-- url     : https://prove2.me/theorems/4e5960d4-8400-54e0-a68a-af1876076a29
-- title:
--   Automorphic: continuous iwasawa Delta diag Pos ennreal
-- statement:
--   The Automorphic construction uses the continuous iwasawa Delta diag Pos ennreal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L79-L81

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

theorem GroundTheory.Automorphic.continuous_iwasawaDelta_diagPos_ennreal :
    Continuous (fun a : diagPosSubgroup n 𝕜 => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)) := by sorry
