-- Prove2me | Theorems.hex_8d.hex_89.Thm_GlobalTheory_CompanionTheory_CptSobProof_cptSob
-- name    : GlobalTheory.CompanionTheory.CptSobProof.cptSob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:54:02.433124+00:00
-- url     : https://prove2.me/theorems/8d8990db-ee7a-5921-9078-d391bfadc686
-- title:
--   Cpt Sob Proof: cpt Sob
-- statement:
--   The Cpt Sob Proof construction uses the cpt Sob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactSobolevEmbedding.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactSobolevEmbedding.lean#L99-L105

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_1c.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSobolevEmbedding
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CptSobProof
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open PositivityTheory.RgBcC.Fc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CptSobProof.cptSob : CptSob := by sorry
