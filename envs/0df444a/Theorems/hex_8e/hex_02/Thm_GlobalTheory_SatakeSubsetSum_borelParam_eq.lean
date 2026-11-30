-- Prove2me | Theorems.hex_8e.hex_02.Thm_GlobalTheory_SatakeSubsetSum_borelParam_eq
-- name    : GlobalTheory.SatakeSubsetSum.borelParam_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:03:54.084563+00:00
-- url     : https://prove2.me/theorems/8e023576-6053-45f2-bfb8-4a88cfef7f0d
-- title:
--   Satake Subset Sum: borel Param eq
-- statement:
--   The Satake Subset Sum construction uses the borel Param eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SatakeSubsetSum.lean#L93-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SatakeSubsetSum.lean#L93-L99

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_6e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeSubsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.SatakeSubsetSum
open Finset

theorem GlobalTheory.SatakeSubsetSum.borelParam_eq (q N : ℕ) (α : Fin N → ℂˣ) (a : Fin N) :
    borelParam q α a = (α a : ℂ) * ((Real.sqrt q : ℝ) : ℂ) ^ (2 * (a : ℤ) - N + 1) := by sorry
