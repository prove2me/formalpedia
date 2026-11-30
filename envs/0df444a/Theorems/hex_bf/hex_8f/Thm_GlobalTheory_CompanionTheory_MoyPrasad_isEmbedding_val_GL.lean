-- Prove2me | Theorems.hex_bf.hex_8f.Thm_GlobalTheory_CompanionTheory_MoyPrasad_isEmbedding_val_GL
-- name    : GlobalTheory.CompanionTheory.MoyPrasad.isEmbedding_val_GL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:05:13.346482+00:00
-- url     : https://prove2.me/theorems/bf8fb76b-1c3a-52c5-ac02-19b8cacb4421
-- title:
--   Moy Prasad: is Embedding val GL
-- statement:
--   The Moy Prasad construction uses the is Embedding val GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCentralContract.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCentralContract.lean#L12-L17

import Mathlib
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_2c.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCentralContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasad
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.IwahoriInj GlobalTheory.DepthZeroJac ValuativeRel Matrix Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.MoyPrasad.isEmbedding_val_GL (n : ℕ) :
    IsEmbedding (Units.val : GL (Fin n) k → Matrix (Fin n) (Fin n) k) := by sorry
