-- Prove2me | Theorems.hex_61.hex_81.Thm_GlobalTheory_CompanionTheory_KerFc_locallyCompact_G
-- name    : GlobalTheory.CompanionTheory.KerFc.locallyCompact_G
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:01:56.31215+00:00
-- url     : https://prove2.me/theorems/6181f1ed-2e00-5500-ab52-a7f6b29f29b4
-- title:
--   Ker Fc: locally Compact G
-- statement:
--   The Ker Fc construction uses the locally Compact G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveIntegralIdentity.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WaveIntegralIdentity.lean#L31-L37

import Mathlib
import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_27.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveIntegralIdentity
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

theorem GlobalTheory.CompanionTheory.KerFc.locallyCompact_G (hL : LgFacts) (n : ℕ) : LocallyCompactSpace (G n) := by sorry
