-- Prove2me | Theorems.hex_86.hex_f5.Thm_GlobalTheory_CompanionTheory_UMod_op_apply
-- name    : GlobalTheory.CompanionTheory.UMod.op_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:42:53.916546+00:00
-- url     : https://prove2.me/theorems/86f5a8cd-6de4-53a9-83de-435eb3555406
-- title:
--   UMod: op apply
-- statement:
--   The UMod construction uses the op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L15-L17

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
import Theorems.hex_aa.hex_3c.Thm_Formalism_L2_Col_LocOp_op_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod

theorem GlobalTheory.CompanionTheory.UMod.op_apply {d : ℕ} (P : Matrix (Fin d) (Fin d) ℂ) (x : EuclideanSpace ℂ (Fin d)) :
    op P x = WithLp.toLp 2 (P *ᵥ x.ofLp) := by sorry
