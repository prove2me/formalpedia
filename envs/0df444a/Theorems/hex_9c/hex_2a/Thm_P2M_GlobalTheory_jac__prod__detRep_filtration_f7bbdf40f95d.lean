-- Prove2me | Theorems.hex_9c.hex_2a.Thm_P2M_GlobalTheory_jac__prod__detRep_filtration_f7bbdf40f95d
-- name    : P2M_GlobalTheory_jac__prod__detRep_filtration_f7bbdf40f95d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:16:31.955632+00:00
-- url     : https://prove2.me/theorems/9c2a2347-f89d-592c-84f1-32b3ce5667ee
-- title:
--   P2 M Global Theory jac  prod  det Rep filtration f7bbdf40f95d: P2 M Global Theory jac  prod  det Rep filtration f7bbdf40f95d
-- statement:
--   The P2 M Global Theory jac  prod  det Rep filtration f7bbdf40f95d construction uses the P2 M Global Theory jac  prod  det Rep filtration f7bbdf40f95d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetPairFiltrationRight.lean#L12-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetDetPairFiltrationRight.lean#L12-L75

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTransposedTwoBlockStatement
import Definitions.hex_b4.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarFirst
import Definitions.hex_5d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetDetPairFiltrationRight
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory

theorem P2M_GlobalTheory_jac__prod__detRep_filtration_f7bbdf40f95d : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.GeometricLemmaFiltration → ∀ (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → ∀ (u v : ℕ) (e : Fin 1 ⊕ Fin (u + v) ≃ Fin (u + (v + 1))) (ϖ : kˣ), ∃ (N : ℕ) (S : Fin (N + 1) → Subrepresentation (jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)))), Monotone S ∧ S 0 = ⊥ ∧ S (Fin.last N) = ⊤ ∧ ∃ t₀ : Fin N, Nonempty ((subQuot (S t₀.succ) (S t₀.castSucc)).Equiv (extTensor (detRep (Fin 1) (χ₂ * absPow k (-(v : ℂ) / 2))) (prod₂ (detRep (Fin u) χ₁) (detRep (Fin v) (χ₂ * absPow k (1 / 2)))))) ∧ ∀ t, t ≠ t₀ → ∀ w ∈ (S t.succ).toSubmodule, jac₂ e (prod₂ (detRep (Fin u) χ₁) (detRep (Fin (v + 1)) χ₂)) (GeneralLinearGroup.scalar (Fin 1) ϖ, 1) w - (((χ₁ * absPow k ((1 - (u : ℂ)) / 2)) ϖ : ℂˣ) : ℂ) • w ∈ (S t.castSucc).toSubmodule := by sorry

alias «GlobalTheory».«jac₂_prod₂_detRep_filtration» := P2M_GlobalTheory_jac__prod__detRep_filtration_f7bbdf40f95d
