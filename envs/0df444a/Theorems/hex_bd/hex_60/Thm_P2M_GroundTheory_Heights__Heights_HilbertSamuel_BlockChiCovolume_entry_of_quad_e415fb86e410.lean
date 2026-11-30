-- Prove2me | Theorems.hex_bd.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_entry_of_quad_e415fb86e410
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_entry_of_quad_e415fb86e410
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:57.163725+00:00
-- url     : https://prove2.me/theorems/bd60dbd2-7511-5898-8248-b17f95705925
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume entry of quad e415fb86e410: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume entry of quad e415fb86e410
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume entry of quad e415fb86e410 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume entry of quad e415fb86e410 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L36-L40

import Mathlib
import Definitions.hex_f3.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlock
import Definitions.hex_9b.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountLattice
import Definitions.hex_40.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockChiCovolume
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Matrix SupBoundCount
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockChiCovolume
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_entry_of_quad_e415fb86e410 {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (hG : ∀ k l, G l k = G k l) (k l : Fin r) :
    G k l = ((Pi.single k 1 + Pi.single l 1) ⬝ᵥ (G *ᵥ (Pi.single k 1 + Pi.single l 1)) -
      Pi.single k 1 ⬝ᵥ (G *ᵥ Pi.single k 1) - Pi.single l 1 ⬝ᵥ (G *ᵥ Pi.single l 1)) / 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockChiCovolume».«entry_of_quad» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_entry_of_quad_e415fb86e410
