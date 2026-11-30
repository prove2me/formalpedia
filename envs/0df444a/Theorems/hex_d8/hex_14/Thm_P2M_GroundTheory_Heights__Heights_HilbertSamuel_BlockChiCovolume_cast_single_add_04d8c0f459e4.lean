-- Prove2me | Theorems.hex_d8.hex_14.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_add_04d8c0f459e4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_add_04d8c0f459e4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:57.707949+00:00
-- url     : https://prove2.me/theorems/d814e63e-1c70-58f5-8b78-fbfceefe7ce8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single add 04d8c0f459e4: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single add 04d8c0f459e4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single add 04d8c0f459e4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single add 04d8c0f459e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L42-L46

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_add_04d8c0f459e4 {r : ℕ} (k l : Fin r) :
    (fun j => (((Pi.single k 1 + Pi.single l 1 : Fin r → ℤ) j : ℤ) : ℝ)) = Pi.single k 1 + Pi.single l 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockChiCovolume».«cast_single_add» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_add_04d8c0f459e4
