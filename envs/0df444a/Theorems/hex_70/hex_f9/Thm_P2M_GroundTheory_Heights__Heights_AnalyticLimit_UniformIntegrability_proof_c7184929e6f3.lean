-- Prove2me | Theorems.hex_70.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:46:47.486331+00:00
-- url     : https://prove2.me/theorems/70f991b6-c531-5f4b-a321-502cd14ab0f7
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Uniform Integrability proof c7184929e6f3: P2 M Ground Theory Heights  Heights Analytic Limit Uniform Integrability proof c7184929e6f3
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Uniform Integrability proof c7184929e6f3 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Uniform Integrability proof c7184929e6f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/UniformIntegrability.lean#L19-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/UniformIntegrability.lean#L19-L69

import Mathlib
import Definitions.hex_25.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassZero
import Definitions.hex_cf.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassStep
import Definitions.hex_51.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassReplace
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_52.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_UniformIntegrability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm.M (mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3 (h₀ : GreenMassZero.Statement) (h₁ : GreenMassStep.Statement)
    (h₂ : GreenMassReplace.Statement) (h₃ : GreenMassError.Statement) :
    UniformIntegrability.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«UniformIntegrability».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3
