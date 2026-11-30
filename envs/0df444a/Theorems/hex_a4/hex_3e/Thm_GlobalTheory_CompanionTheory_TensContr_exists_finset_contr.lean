-- Prove2me | Theorems.hex_a4.hex_3e.Thm_GlobalTheory_CompanionTheory_TensContr_exists_finset_contr
-- name    : GlobalTheory.CompanionTheory.TensContr.exists_finset_contr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:29:37.950129+00:00
-- url     : https://prove2.me/theorems/a43e5ae4-9e53-522c-be80-77905339c3e4
-- title:
--   Tens Contr: exists finset contr
-- statement:
--   The Tens Contr construction uses the exists finset contr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigen.lean#L53-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TensorEigen.lean#L53-L72

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_ec.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensContr
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.TensContr.exists_finset_contr (v : V ⊗[ℂ] W) :
    ∃ s : Finset V, ∀ l, contr v l ∈ Submodule.span ℂ (s : Set V) := by sorry
