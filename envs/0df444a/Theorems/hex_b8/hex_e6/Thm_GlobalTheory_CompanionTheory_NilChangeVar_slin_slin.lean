-- Prove2me | Theorems.hex_b8.hex_e6.Thm_GlobalTheory_CompanionTheory_NilChangeVar_slin_slin
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.slin_slin
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:18:27.890524+00:00
-- url     : https://prove2.me/theorems/b8e6014e-940d-5fc3-88d9-57f36a5a79b5
-- title:
--   Nil Change Var: slin slin
-- statement:
--   The Nil Change Var construction uses the slin slin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L298-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L298-L304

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
variable {n : ℕ}
local notation "cj" => (starRingEnd ℂ)
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
variable {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.CompanionTheory.NilChangeVar.slin_slin (d : GL (Fin n) ℂ) (X : Mx) :
    slin d (slin d X) = (d * thetaR cj n d).val * X * (d * thetaR cj n d)⁻¹.val := by sorry
