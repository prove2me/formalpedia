-- Prove2me | Theorems.hex_b7.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_coords_inhabited_61090712e206
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_coords_inhabited_61090712e206
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:21:51.639185+00:00
-- url     : https://prove2.me/theorems/b77905e9-88ca-54b1-995e-e5b3ebad8fb0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max coords inhabited 61090712e206: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max coords inhabited 61090712e206
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max coords inhabited 61090712e206 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Norm Max coords inhabited 61090712e206 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFibreNormMax.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsFibreNormMax.lean#L36-L47

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_74.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreNormMax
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open ProjLine

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_coords_inhabited_61090712e206 :
    (∀ k : Unit, 1 ≤ (fun _ : Unit => 1) k) ∧
      (∀ j : Fin 2, IsMultiHomog (X ⟨(), j⟩ : MRing (GlobalTheory (Fin 2))) (fun _ => 1)) ∧
      ∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∃ j : Fin 2,
        eval z (map (Int.castRingHom ℂ) (X ⟨(), j⟩ : MRing (GlobalTheory (Fin 2)))) ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreNormMax».«coords_inhabited» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreNormMax_coords_inhabited_61090712e206
