-- Prove2me | Theorems.hex_78.hex_e2.Thm_GlobalTheory_CompanionTheory_SW_HaarUnit_norm_inv_unit
-- name    : GlobalTheory.CompanionTheory.SW.HaarUnit.norm_inv_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:15.8234+00:00
-- url     : https://prove2.me/theorems/78e2f1bb-171b-5f6f-ac03-8cc22dd92cb3
-- title:
--   Haar Unit: norm inv unit
-- statement:
--   The Haar Unit construction uses the norm inv unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteAdeleHaarScalingTotallyReal.lean#L10-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InfiniteAdeleHaarScalingTotallyReal.lean#L10-L26

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_53.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteAdeleHaarScalingTotallyReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HaarUnit

theorem GlobalTheory.CompanionTheory.SW.HaarUnit.norm_inv_unit (F : Type) [Field F] [NumberField F] (hF : IsTotallyReal F)
    (n : (InfiniteAdeleRing F)ˣ) :
    ‖((n⁻¹ : (InfiniteAdeleRing F)ˣ) : InfiniteAdeleRing F)‖ =
      ((∏ w : InfinitePlace F, ‖(n : InfiniteAdeleRing F) w‖₊)⁻¹ : ℝ≥0) := by sorry
