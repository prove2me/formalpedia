-- Prove2me | Theorems.hex_99.hex_65.Thm_P2M_GroundTheory_Heights__Heights_ComplexSets_leadIdeal_isHomogeneous_0f8b72e7cb02
-- name    : P2M_GroundTheory_Heights__Heights_ComplexSets_leadIdeal_isHomogeneous_0f8b72e7cb02
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T03:16:37.866343+00:00
-- url     : https://prove2.me/theorems/9965da29-a209-4464-b31f-70c7719db841
-- title:
--   P2 M Ground Theory Heights  Heights Complex Sets lead Ideal is Homogeneous 0f8b72e7cb02: P2 M Ground Theory Heights  Heights Complex Sets lead Ideal is Homogeneous 0f8b72e7cb02
-- statement:
--   The P2 M Ground Theory Heights  Heights Complex Sets lead Ideal is Homogeneous 0f8b72e7cb02 construction uses the P2 M Ground Theory Heights  Heights Complex Sets lead Ideal is Homogeneous 0f8b72e7cb02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PConeAvoidsExists.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PConeAvoidsExists.lean#L18-L22

import Mathlib
import Definitions.hex_ca.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StConeAvoidsExists
import Definitions.hex_d3.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLeadIdealDim
import Definitions.hex_c5.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLinearFormCut
import Definitions.hex_99.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StHomogDimZeroPow
import Definitions.hex_b0.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PConeAvoidsExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
variable {n : ℕ}

theorem P2M_GroundTheory_Heights__Heights_ComplexSets_leadIdeal_isHomogeneous_0f8b72e7cb02 (J : Ideal (MvPolynomial (Fin n) ℂ)) :
    (leadIdeal J).IsHomogeneous (homogeneousSubmodule (Fin n) ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ComplexSets».«leadIdeal_isHomogeneous» := P2M_GroundTheory_Heights__Heights_ComplexSets_leadIdeal_isHomogeneous_0f8b72e7cb02
