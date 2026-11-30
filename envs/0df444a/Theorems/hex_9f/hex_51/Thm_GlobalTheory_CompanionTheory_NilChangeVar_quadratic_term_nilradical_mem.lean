-- Prove2me | Theorems.hex_9f.hex_51.Thm_GlobalTheory_CompanionTheory_NilChangeVar_quadratic_term_nilradical_mem
-- name    : GlobalTheory.CompanionTheory.NilChangeVar.quadratic_term_nilradical_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:44:57.10512+00:00
-- url     : https://prove2.me/theorems/9f51f84a-ee77-4c37-9033-21f615704c31
-- title:
--   Nil Change Var: quadratic term nilradical mem
-- statement:
--   The Nil Change Var construction uses the quadratic term nilradical mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L363-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfCommuteOfSeparable.lean#L363-L374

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

theorem GlobalTheory.CompanionTheory.NilChangeVar.quadratic_term_nilradical_mem (d : GL (Fin n) ℂ) (h1 : perpD cj d W₁ = W₂) (h2 : perpD cj d W₂ = W₁) {X : Mx}
    (hX : X ∈ nilrad W₁ W₂) :
    (∀ y, quad d X *ᵥ y ∈ W₁) ∧ ∀ y ∈ W₂, quad d X *ᵥ y = 0 := by sorry
