-- Prove2me | Theorems.hex_d0.hex_75.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_smul_mem_span_extend_4ecd49c4e429
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_smul_mem_span_extend_4ecd49c4e429
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:39.95299+00:00
-- url     : https://prove2.me/theorems/d075e189-91ec-4c74-a57a-d74653dab9b3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman smul mem span extend 4ecd49c4e429: P2 M Ground Theory Heights  Heights Kleiman smul mem span extend 4ecd49c4e429
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman smul mem span extend 4ecd49c4e429 construction uses the P2 M Ground Theory Heights  Heights Kleiman smul mem span extend 4ecd49c4e429 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExtendTwist.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExtendTwist.lean#L36-L41

import Mathlib
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_35.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExtendTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
open scoped Pointwise
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {F : Type u} [Field F] [Algebra S F] [Algebra F Ω] [IsScalarTower S F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_smul_mem_span_extend_4ecd49c4e429 {I : Chart x} (P : Set Ω) (a : chartRing S x I) {y : Ω}
    (hy : y ∈ Submodule.span (chartRing F x I) P) : a • y ∈ Submodule.span (chartRing F x I) P := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«smul_mem_span_extend» := P2M_GroundTheory_Heights__Heights_Kleiman_smul_mem_span_extend_4ecd49c4e429
