-- Prove2me | Theorems.hex_78.hex_75.Thm_GlobalTheory_CompanionTheory_NullFr_CoverStep_gU_neg_mul
-- name    : GlobalTheory.CompanionTheory.NullFr.CoverStep.gU_neg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:58.195944+00:00
-- url     : https://prove2.me/theorems/78757418-eeba-4f4b-a92e-e558fd89ae20
-- title:
--   Cover Step: g U neg mul
-- statement:
--   The Cover Step construction uses the g U neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PointEqTranslate.lean#L60-L67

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

theorem GlobalTheory.CompanionTheory.NullFr.CoverStep.gU_neg_mul (i : Fin t) (c : Fin t → A) (hc : c i = 0) : gU i (-c) * gU i c = 1 := by sorry
