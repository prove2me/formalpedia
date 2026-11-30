-- Prove2me | Theorems.hex_ac.hex_0d.Thm_GlobalTheory_CompanionTheory_KerFc_rowExists_of_factor
-- name    : GlobalTheory.CompanionTheory.KerFc.rowExists_of_factor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:01:45.201586+00:00
-- url     : https://prove2.me/theorems/ac0dfebc-1f4a-51d4-a26e-ece122961061
-- title:
--   Ker Fc: row Exists of factor
-- statement:
--   The Ker Fc construction uses the row Exists of factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowExists.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelRowExists.lean#L16-L32

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_af.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelRowExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KerFc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.CompanionTheory.KerFc.rowExists_of_factor (hFac : FactorRapid) (hEv : EvAdj) : RowExists := by sorry
