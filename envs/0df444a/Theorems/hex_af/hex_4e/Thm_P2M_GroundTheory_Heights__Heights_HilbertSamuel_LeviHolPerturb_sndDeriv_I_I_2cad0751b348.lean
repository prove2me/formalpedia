-- Prove2me | Theorems.hex_af.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_sndDeriv_I_I_2cad0751b348
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_sndDeriv_I_I_2cad0751b348
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:35.382649+00:00
-- url     : https://prove2.me/theorems/af4e88c9-98a6-5a12-b9e9-adbd0f7e0ecb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb snd Deriv I I 2cad0751b348: P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb snd Deriv I I 2cad0751b348
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb snd Deriv I I 2cad0751b348 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Levi Hol Perturb snd Deriv I I 2cad0751b348 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L77-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviHolPerturb.lean#L77-L101

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_a0.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviHolPerturb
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.LeviHolPerturb
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_sndDeriv_I_I_2cad0751b348 {φ : (J → ℂ) → ℂ} {z : J → ℂ} (hφ : AnalyticAt ℂ φ z) (a : J → ℂ) :
    fderiv ℝ (fderiv ℝ φ) z (Complex.I • a) (Complex.I • a) = - fderiv ℝ (fderiv ℝ φ) z a a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LeviHolPerturb».«sndDeriv_I_I» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LeviHolPerturb_sndDeriv_I_I_2cad0751b348
