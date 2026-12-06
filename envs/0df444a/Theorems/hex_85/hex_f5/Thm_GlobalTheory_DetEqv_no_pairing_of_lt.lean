-- Prove2me | Theorems.hex_85.hex_f5.Thm_GlobalTheory_DetEqv_no_pairing_of_lt
-- name    : GlobalTheory.DetEqv.no_pairing_of_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:10:56.865764+00:00
-- url     : https://prove2.me/theorems/85f5df1e-28db-50be-a30a-019708a4c8a7
-- title:
--   Det Eqv: no pairing of lt
-- statement:
--   The Det Eqv construction uses the no pairing of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean#L91-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean#L91-L172

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_8c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransposeInvLeviEmb
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
import Definitions.hex_09.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfApplyOne
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.PRep
open GlobalTheory GlobalTheory.DetEqv
open GlobalTheory.DetEqv.Pairing

theorem GlobalTheory.DetEqv.no_pairing_of_lt : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (x x' n : ℕ), n < x' → ∀ (α β : kˣ →* ℂˣ), GlobalTheory.SmGL.IsSmoothChar α → GlobalTheory.SmGL.IsSmoothChar β → (∀ t : ℝ, α * β⁻¹ ≠ GlobalTheory.SmGL.absPow k (t : ℂ)) →
    ∀ P : GlobalTheory.SmGL.IndSp (GlobalTheory.ThK.MidJac.e2 x x') (GlobalTheory.SmGL.ofChar (GlobalTheory.ThK.DetProd.twoDet x x' α β)) →ₗ[ℂ]
        GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + x')) k) →ₗ[ℂ] ℂ,
      (∀ (h : GL (Fin (x + x')) k) u (Φ Φ' : GlobalTheory.SplitWeil.SB (Matrix (Fin n) (Fin (x + x')) k)),
        (∀ X, (Φ' : Matrix (Fin n) (Fin (x + x')) k → ℂ) X = ((α (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) *
          ((GlobalTheory.SplitWeil.nabs k (Matrix.GeneralLinearGroup.det h) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
          (Φ : Matrix (Fin n) (Fin (x + x')) k → ℂ) (X * Matrix.transpose ((h⁻¹ : GL (Fin (x + x')) k) : Matrix (Fin (x + x')) (Fin (x + x')) k))) →
        P (GlobalTheory.ThK.MidJac.detInd x x' α β h u) Φ' = P u Φ) →
      P = 0 := by sorry
