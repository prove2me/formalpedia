-- Prove2me | Theorems.hex_bf.hex_6b.Thm_GroundTheory_Automorphic_GJGlobal_integral_splitHaar
-- name    : GroundTheory.Automorphic.GJGlobal.integral_splitHaar
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:53:54.431129+00:00
-- url     : https://prove2.me/theorems/bf6b1b73-7c25-56c7-af36-81095b3bee7c
-- title:
--   GJGlobal: integral split Haar
-- statement:
--   The GJGlobal construction uses the integral split Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L41-L45

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJGlobal.integral_splitHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (H : AdelicGLn.AdelicGL K n → E) :
    ∫ g, H g ∂splitHaar hn μ =
      ∫ p, H ((p.1 : AdelicGLn.AdelicGL K n) * centralSection K n p.2) ∂(μ.prod posRealMeasure) := by sorry
