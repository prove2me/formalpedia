-- Prove2me | Theorems.hex_4d.hex_82.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_mem_span_of_mul_mem_1305540e2c9f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_mem_span_of_mul_mem_1305540e2c9f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:22:43.22825+00:00
-- url     : https://prove2.me/theorems/4d829983-f0f4-5ade-8a79-2dcbd7876c66
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section mem span of mul mem 1305540e2c9f: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section mem span o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section mem span of mul mem 1305540e2c9f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Regular Section mem span of mul mem 1305540e2c9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneRegularSection.lean#L21-L32

import Mathlib
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_57.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneRegularSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.HyperplaneRegularSection

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_mem_span_of_mul_mem_1305540e2c9f {A : Type*} [CommRing A] [IsNoetherianRing A] (f w u : A)
    (hw : ∀ p ∈ associatedPrimes A (A ⧸ Ideal.span {f}), w ∉ p) (h : w * u ∈ Ideal.span {f}) :
    u ∈ Ideal.span {f} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneRegularSection».«mem_span_of_mul_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneRegularSection_mem_span_of_mul_mem_1305540e2c9f
