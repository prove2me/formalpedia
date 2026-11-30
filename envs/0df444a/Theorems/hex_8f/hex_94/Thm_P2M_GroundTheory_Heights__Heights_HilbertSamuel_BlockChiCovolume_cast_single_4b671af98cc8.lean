-- Prove2me | Theorems.hex_8f.hex_94.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_4b671af98cc8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_4b671af98cc8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:58.821954+00:00
-- url     : https://prove2.me/theorems/8f945a1a-d499-5d0e-9122-86172df790df
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single 4b671af98cc8: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single 4b671af98cc8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single 4b671af98cc8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Chi Covolume cast single 4b671af98cc8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockChiCovolume.lean#L48-L52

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_4b671af98cc8 {r : ℕ} (k : Fin r) :
    (fun j => (((Pi.single k 1 : Fin r → ℤ) j : ℤ) : ℝ)) = Pi.single k 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockChiCovolume».«cast_single» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockChiCovolume_cast_single_4b671af98cc8
