-- Prove2me | Theorems.hex_cd.hex_ce.Thm_GlobalTheory_DetEqv_Pairing_stab_mem_nhds
-- name    : GlobalTheory.DetEqv.Pairing.stab_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:11:56.129806+00:00
-- url     : https://prove2.me/theorems/cdce7667-09ec-50bb-be2e-9c690aa3d570
-- title:
--   Pairing: stab mem nhds
-- statement:
--   The Pairing construction uses the stab mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean#L47-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfApplyOne.lean#L47-L63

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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Pairing
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.DetEqv.Pairing.stab_mem_nhds (α : kˣ →* ℂˣ) (hα : IsSmoothChar α) {n d : ℕ} (Φ : SB (Matrix (Fin n) (Fin d) k)) :
    {h : GL (Fin d) k | ∀ X, (Φ : Matrix (Fin n) (Fin d) k → ℂ) X =
      ((α (Matrix.GeneralLinearGroup.det h))⁻¹ : ℂˣ) *
        ((nabs k (Matrix.GeneralLinearGroup.det h) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) *
        (Φ : Matrix (Fin n) (Fin d) k → ℂ) (X * Matrix.transpose ((h⁻¹ : GL (Fin d) k) : Matrix (Fin d) (Fin d) k))} ∈
      nhds (1 : GL (Fin d) k) := by sorry
