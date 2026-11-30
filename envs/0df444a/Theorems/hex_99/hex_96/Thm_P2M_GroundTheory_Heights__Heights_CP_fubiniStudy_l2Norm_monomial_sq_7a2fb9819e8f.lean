-- Prove2me | Theorems.hex_99.hex_96.Thm_P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f
-- name    : P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:10:19.110061+00:00
-- url     : https://prove2.me/theorems/9996dcb0-2a02-540b-8192-9eb08ae0c56b
-- title:
--   P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm monomial sq 7a2fb9819e8f: P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm monomial sq 7a2fb9819e8f
-- statement:
--   The P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm monomial sq 7a2fb9819e8f construction uses the P2 M Ground Theory Heights  Heights CP fubini Study l2 Norm monomial sq 7a2fb9819e8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L236-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FubiniStudy.lean#L236-L267

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f (a : Fin (N + 1) →₀ ℕ) :
    l2Norm (N := N) a.degree (monomial a (1 : ℂ)) ^ 2 =
      (∏ i, ((a i).factorial : ℝ)) * N.factorial / (a.degree + N).factorial := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«fubiniStudy_l2Norm_monomial_sq» := P2M_GroundTheory_Heights__Heights_CP_fubiniStudy_l2Norm_monomial_sq_7a2fb9819e8f
