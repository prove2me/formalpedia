-- Prove2me | Theorems.hex_55.hex_9f.Thm_GlobalTheory_CompanionTheory_NilChangeVar_continuous_slin
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.continuous_slin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:17:48.091674+00:00
-- url     : https://prove2.me/theorems/559f3ecc-c28e-554c-8bd6-5fd9e2b1b0dc
-- title:
--   Nil Change Var: continuous slin
-- statement:
--   The Nil Change Var construction uses the continuous slin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L394-L396
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L394-L396

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
local notation "cj" => (starRingEnd ℂ)
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ

theorem GlobalTheory.CompanionTheory.NilChangeVar.continuous_slin (d : GL (Fin n) ℂ) : Continuous (slin d) := by sorry
