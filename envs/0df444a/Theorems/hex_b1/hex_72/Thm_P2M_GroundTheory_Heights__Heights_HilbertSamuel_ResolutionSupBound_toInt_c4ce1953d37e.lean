-- Prove2me | Theorems.hex_b1.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_toInt_c4ce1953d37e
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_toInt_c4ce1953d37e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:14.912279+00:00
-- url     : https://prove2.me/theorems/b172f805-4fec-5091-a3c7-153510ba5079
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound to Int c4ce1953d37e: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound to Int c4ce1953d37e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound to Int c4ce1953d37e construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound to Int c4ce1953d37e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionSup.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsResolutionSup.lean#L29-L38

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_toInt_c4ce1953d37e (h : ResolutionSupBound.Statement) :
    ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (d : HSMDatum D Ω κ),
      ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n →
        ∀ z ∈ pts (coordIdeal ℤ d.x),
          ptNorm d.m (Int.castRingHom ℂ) n f z ≤ C * (n : ℝ) ^ ((D : ℝ) / 2) * resolutionVolumeL2 d n f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionSupBound».«toInt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_toInt_c4ce1953d37e
