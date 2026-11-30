-- Prove2me | Theorems.hex_a2.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_ptsIntegral_add_locConst_f68b0dde118a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_ptsIntegral_add_locConst_f68b0dde118a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:50:43.45814+00:00
-- url     : https://prove2.me/theorems/a227e688-a52b-597d-89ac-39a7ef83f90a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection pts Integral add loc Const f68b0dde118a: P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection pts Integral add lo
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection pts Integral add loc Const f68b0dde118a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Twist Intersection pts Integral add loc Const f68b0dde118a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistIntersection.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwistIntersection.lean#L43-L49

import Mathlib
import Definitions.hex_63.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersection
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_43.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwistIntersection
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwistIntersection
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_ptsIntegral_add_locConst_f68b0dde118a (P : Ideal (MRing ι)) {e : ℕ} {φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ}
    (h : ∀ j, ∀ z ∈ mcPts P, ∃ c : ℝ, ∀ᶠ u in 𝓝 z, φ' j u = φ j u + c) (g : ((Σ k, ι k) → ℂ) → ℝ) :
    ptsIntegral P φ' g = ptsIntegral P φ g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwistIntersection».«ptsIntegral_add_locConst» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwistIntersection_ptsIntegral_add_locConst_f68b0dde118a
