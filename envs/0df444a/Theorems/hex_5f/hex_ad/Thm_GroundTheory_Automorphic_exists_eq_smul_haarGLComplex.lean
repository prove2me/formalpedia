-- Prove2me | Theorems.hex_5f.hex_ad.Thm_GroundTheory_Automorphic_exists_eq_smul_haarGLComplex
-- name    : GroundTheory.Automorphic.exists_eq_smul_haarGLComplex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:43:05.218501+00:00
-- url     : https://prove2.me/theorems/5fadbd8b-fa32-53c1-8376-8cea9d35f2ed
-- title:
--   Automorphic: exists eq smul haar GLComplex
-- statement:
--   The Automorphic construction uses the exists eq smul haar GLComplex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L451-L453
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/RealIwasawaIntegration.lean#L451-L453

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
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]

theorem GroundTheory.Automorphic.exists_eq_smul_haarGLComplex (μG : Measure (GL n ℂ)) [μG.IsHaarMeasure] :
    ∃ s : ℝ≥0, s ≠ 0 ∧ μG = s • haarGLComplex (Measure.addHaar : Measure (Matrix n n ℂ)) := by sorry
