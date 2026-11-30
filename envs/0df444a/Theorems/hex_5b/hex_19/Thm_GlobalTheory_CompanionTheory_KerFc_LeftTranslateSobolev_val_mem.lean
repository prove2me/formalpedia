-- Prove2me | Theorems.hex_5b.hex_19.Thm_GlobalTheory_CompanionTheory_KerFc_LeftTranslateSobolev_val_mem
-- name    : GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.val_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:28:53.524061+00:00
-- url     : https://prove2.me/theorems/5b19c273-ba74-51c5-9d4d-37321dbbc7f0
-- title:
--   Left Translate Sobolev: val mem
-- statement:
--   The Left Translate Sobolev construction uses the val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateSobolev.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeftTranslateSobolev.lean#L27-L29

import Definitions.hex_8c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorRapid
import Definitions.hex_8d.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftTranslateSobolev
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
open GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KerFc.LeftTranslateSobolev.val_mem (x : G n) : x.val ∈ GLs n := by sorry
