-- Prove2me | Theorems.hex_d2.hex_58.Thm_GlobalTheory_CompanionTheory_NullFr_CoverStep_mul_gU_gD_apply
-- name    : GlobalTheory.CompanionTheory.NullFr.CoverStep.mul_gU_gD_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:54.62913+00:00
-- url     : https://prove2.me/theorems/d258214d-a85b-5107-9e34-d8f4f6f18d1a
-- title:
--   Cover Step: mul g U g D apply
-- statement:
--   The Cover Step construction uses the mul g U g D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L50-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L50-L58

import Mathlib
import Definitions.hex_42.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFieldIdemOne
import Definitions.hex_d7.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PointEqTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter GlobalTheory.CompanionTheory.NullFr
open scoped NNReal ENNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NullFr GlobalTheory.CompanionTheory.NullFr.CoverStep
variable {A : Type} [CommRing A] {a r t : ℕ}

theorem GlobalTheory.CompanionTheory.NullFr.CoverStep.mul_gU_gD_apply {m : ℕ} (M : Fx A m t) (i : Fin t) (c : Fin t → A) (u' : A) (p : Fin m)
    (j : Fin t) :
    (M * gU i (-c) * gD i u') p j =
      if j = i then u' * (M p i - ∑ k, c k * M p k) else M p j := by sorry
