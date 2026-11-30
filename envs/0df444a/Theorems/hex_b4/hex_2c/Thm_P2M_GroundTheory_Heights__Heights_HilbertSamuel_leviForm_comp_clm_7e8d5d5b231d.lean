-- Prove2me | Theorems.hex_b4.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_comp_clm_7e8d5d5b231d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_comp_clm_7e8d5d5b231d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:27:59.626231+00:00
-- url     : https://prove2.me/theorems/b42c93f4-5fe9-5725-933f-8d566ce1e2f8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form comp clm 7e8d5d5b231d: P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form comp clm 7e8d5d5b231d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form comp clm 7e8d5d5b231d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel levi Form comp clm 7e8d5d5b231d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseSemipos.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseSemipos.lean#L14-L31

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_a5.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseSemipos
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
open scoped Topology
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_comp_clm_7e8d5d5b231d {J : Type*} [Fintype J] (φ : (J → ℂ) → ℝ) (L : (J → ℂ) →L[ℝ] (J → ℂ))
    (hL : ∀ w, L (Complex.I • w) = Complex.I • L w) (z : J → ℂ)
    (hφ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ φ (L y))
    (hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) (L z)) (w : J → ℂ) :
    leviForm (φ ∘ L) z w = leviForm φ (L z) (L w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«leviForm_comp_clm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_comp_clm_7e8d5d5b231d
