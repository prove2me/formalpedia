-- Prove2me | Theorems.hex_b5.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_hilbFn_eq_finrank_cd2ad45ca776
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_hilbFn_eq_finrank_cd2ad45ca776
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:20:50.50745+00:00
-- url     : https://prove2.me/theorems/b572b2a5-cf55-55ac-bacf-90371d868cb5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb hilb Fn eq finrank cd2ad45ca776: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb hilb Fn eq finrank cd2ad45ca776
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb hilb Fn eq finrank cd2ad45ca776 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Image Hilb hilb Fn eq finrank cd2ad45ca776 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L92-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockImageHilb.lean#L92-L116

import Mathlib
import Definitions.hex_9d.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageHilb
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageHilb
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_hilbFn_eq_finrank_cd2ad45ca776 (y : (Σ k, ι k) → Ω) (a : K → ℕ) :
    NumbersDVR.hilbFn ((mCoordIdeal y).map (MvPolynomial.map (Int.castRingHom ℚ))) (fun k => (a k : ℤ)) =
      Module.finrank ℚ (valSpan (NumbersDVR.blockWeight ι) y a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockImageHilb».«hilbFn_eq_finrank» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_hilbFn_eq_finrank_cd2ad45ca776
