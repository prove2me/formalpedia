-- Prove2me | Theorems.hex_67.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_congr_integrand_514dace55faa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_congr_integrand_514dace55faa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:46.960478+00:00
-- url     : https://prove2.me/theorems/67cbf19c-ba8c-5bee-9085-e0babb4acd56
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel pts Integral congr integrand 514dace55faa: P2 M Ground Theory Heights  Heights Hilbert Samuel pts Integral congr integrand 514dace55faa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel pts Integral congr integrand 514dace55faa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel pts Integral congr integrand 514dace55faa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceIntegral.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPieceIntegral.lean#L13-L25

import Mathlib
import Definitions.hex_76.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceIntegral
import Definitions.hex_6c.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsClopenDegree
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks
import Definitions.hex_b4.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPieceIntegral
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_congr_integrand_514dace55faa {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι)) {e : ℕ} (φ : Fin e → ((Σ k, ι k) → ℂ) → ℝ) {g g' : ((Σ k, ι k) → ℂ) → ℝ}
    (hg : ∀ z ∈ mcPts P, g z = g' z) : ptsIntegral P φ g = ptsIntegral P φ g' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ptsIntegral_congr_integrand» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ptsIntegral_congr_integrand_514dace55faa
