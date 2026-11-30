-- Prove2me | Theorems.hex_63.hex_10.Thm_P2M_GroundTheory_Heights__Heights_NormalModelPlace_not_isUnit_mk_of_mem_maximalIdeal_e8ca2533531e
-- name    : P2M_GroundTheory_Heights__Heights_NormalModelPlace_not_isUnit_mk_of_mem_maximalIdeal_e8ca2533531e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:39:13.545241+00:00
-- url     : https://prove2.me/theorems/63105727-8f0d-5e75-8e62-3277f88dcc12
-- title:
--   P2 M Ground Theory Heights  Heights Normal Model Place not is Unit mk of mem maximal Ideal e8ca2533531e: P2 M Ground Theory Heights  Heights Normal Model Place not is Unit mk of mem maximal Ideal e8ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Normal Model Place not is Unit mk of mem maximal Ideal e8ca2533531e construction uses the P2 M Ground Theory Heights  Heights Normal Model Place not is Unit mk of mem maximal Ideal e8ca2533531e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PNormalModelPlace.lean#L29-L38

import Mathlib
import Definitions.hex_b6.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StNormalModelPlace
import Definitions.hex_b2.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PNormalModelPlace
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
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NormalModelPlace

theorem P2M_GroundTheory_Heights__Heights_NormalModelPlace_not_isUnit_mk_of_mem_maximalIdeal_e8ca2533531e {L : Type*} [CommRing L] [IsLocalRing L] {I : Ideal L} (hI : I ≠ ⊤)
    {z : L} (hz : z ∈ IsLocalRing.maximalIdeal L) : ¬ IsUnit (Ideal.Quotient.mk I z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NormalModelPlace».«not_isUnit_mk_of_mem_maximalIdeal» := P2M_GroundTheory_Heights__Heights_NormalModelPlace_not_isUnit_mk_of_mem_maximalIdeal_e8ca2533531e
