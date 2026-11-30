-- Prove2me | Theorems.hex_d2.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_normRatio_torus_621a78fe074d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_normRatio_torus_621a78fe074d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:20:07.558048+00:00
-- url     : https://prove2.me/theorems/d2080b7f-9955-5d5c-8f36-c518f5c0dfc7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block norm Ratio torus 621a78fe074d: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block norm Ratio torus 621a78fe074d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block norm Ratio torus 621a78fe074d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup Bound Block norm Ratio torus 621a78fe074d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundBlock.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSupBoundBlock.lean#L33-L43

import Mathlib
import Definitions.hex_80.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundBlock
import Definitions.hex_29.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergman
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_normRatio_torus_621a78fe074d {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n)) (A : HermLine ι)
    (hA : A.a = unitDeg k₀) {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    ‖eval z (map (Int.castRingHom ℂ) f)‖ / A.h z ^ n = ‖eval z' (map (Int.castRingHom ℂ) f)‖ / A.h z' ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupBoundBlock».«normRatio_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_normRatio_torus_621a78fe074d
