-- Prove2me | Theorems.hex_79.hex_05.Thm_GlobalTheory_CompanionTheory_GE_GNoeth_gradedNoeth
-- name    : GlobalTheory.CompanionTheory.GE.GNoeth.gradedNoeth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T21:00:43.218289+00:00
-- url     : https://prove2.me/theorems/79056c2f-858d-5b71-9919-69366ad4db0a
-- title:
--   GNoeth: graded Noeth
-- statement:
--   The GNoeth construction uses the graded Noeth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedNoetherian.lean#L59-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedNoetherian.lean#L59-L213

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_4d.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedNoetherian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DirectSum
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.GNoeth
variable {R : Type} [CommRing R] {M : ℕ → Type} [∀ e, AddCommGroup (M e)] [∀ e, Module R (M e)]

theorem GlobalTheory.CompanionTheory.GE.GNoeth.gradedNoeth : GradedNoeth := by sorry
