-- Prove2me | Theorems.hex_65.hex_cd.Thm_GlobalTheory_T_weil_matrix_transport_schwartz
-- name    : GlobalTheory.T.weil_matrix_transport_schwartz
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:54:00.91121+00:00
-- url     : https://prove2.me/theorems/65cd6ab2-f21d-54da-807a-304fb38077df
-- title:
--   T: weil matrix transport schwartz
-- statement:
--   The T construction uses the weil matrix transport schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartzStatement.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartzStatement.lean#L8-L28

import Mathlib
import Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz
import Mathlib
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_77.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_matrix_transport_schwartz : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} (ψ0 : AddChar k ℂ), Continuous ψ0 → ψ0 ≠ 1 →
    ∀ (ι : ((Fin d × Fin n → k) → ℂ) →ₗ[ℂ] (Matrix (Fin d) (Fin n) k → ℂ)),
    Set.BijOn ι (GlobalTheory.WeilM.SB (Fin d × Fin n → k) : Set _) (GlobalTheory.WeilM.SB (Matrix (Fin d) (Fin n) k) : Set _) →
    ∀ (Tr : Matrix (Fin d) (Fin n) k → ((Fin d × Fin n → k) → ℂ) → (Fin d × Fin n → k) → ℂ)
      (Mu : (Matrix (Fin d) (Fin n) k →ₗ[k] k) → ((Fin d × Fin n → k) → ℂ) → (Fin d × Fin n → k) → ℂ),
    (∀ C, ∀ φ ∈ GlobalTheory.WeilM.SB _, Tr C φ ∈ GlobalTheory.WeilM.SB _ ∧ ι (Tr C φ) = fun Y => ι φ (Y + C)) →
    (∀ l, ∀ φ ∈ GlobalTheory.WeilM.SB _, Mu l φ ∈ GlobalTheory.WeilM.SB _ ∧ ι (Mu l φ) = fun Y => ψ0 (l Y) * ι φ Y) →
    (∀ μ : @MeasureTheory.Measure (Fin d × Fin n → k) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ C, ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ φ' ∈ GlobalTheory.WeilM.SB _,
        ∫ y, Tr C φ y * (starRingEnd ℂ) (Tr C φ' y) ∂μ = ∫ y, φ y * (starRingEnd ℂ) (φ' y) ∂μ) →
    (∀ μ : @MeasureTheory.Measure (Fin d × Fin n → k) (borel _), @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∀ l, ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ φ' ∈ GlobalTheory.WeilM.SB _,
        ∫ y, Mu l φ y * (starRingEnd ℂ) (Mu l φ' y) ∂μ = ∫ y, φ y * (starRingEnd ℂ) (φ' y) ∂μ) →
    ∀ (S : GL (Fin n) k → ((Fin d × Fin n → k) → ℂ) → (Fin d × Fin n → k) → ℂ),
    (∀ g, ∀ φ ∈ GlobalTheory.WeilM.SB _, S g φ ∈ GlobalTheory.WeilM.SB _) →
    (∀ g, ∀ φ ∈ GlobalTheory.WeilM.SB _, ∀ μ : @MeasureTheory.Measure (Fin d × Fin n → k) (borel _),
      @MeasureTheory.Measure.IsAddHaarMeasure _ _ _ (borel _) μ → ∫⁻ y, ‖S g φ y‖ₑ ^ 2 ∂μ = ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂μ) →
    ∀ χ : kˣ →* ℂˣ, (∀ g, ∀ φ ∈ GlobalTheory.WeilM.SB _, ι (S g φ) = fun Y => (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * ι φ (Y * g.val)) →
    ∃ ν : kˣ →* ℂˣ, (∀ x, ‖(ν x : ℂ)‖ = 1) ∧ ∀ g : GL (Fin n) k,
      (χ (Matrix.GeneralLinearGroup.det g) : ℂ) = ν (Matrix.GeneralLinearGroup.det g) * GlobalTheory.SplitFlip.apow (Matrix.GeneralLinearGroup.det g) ((d : ℂ) / 2) := by sorry
