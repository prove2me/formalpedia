-- Prove2me | Theorems.hex_88.hex_2b.Thm_GlobalTheory_CompanionTheory_DenseCpt_val_emb
-- name    : GlobalTheory.CompanionTheory.DenseCpt.val_emb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:01:23.471535+00:00
-- url     : https://prove2.me/theorems/882bc560-3511-52d0-bb8c-0c253ec3c780
-- title:
--   Dense Cpt: val emb
-- statement:
--   The Dense Cpt construction uses the val emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDomainFacts.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseDomainFacts.lean#L15-L19

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_13.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseDomainFacts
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
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DenseCpt
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc

theorem GlobalTheory.CompanionTheory.DenseCpt.val_emb (n : ℕ) : IsOpenEmbedding (Units.val : G n → Mat n) := by sorry
