-- Prove2me | Theorems.hex_80.hex_2e.Thm_GlobalTheory_NormalCore_pv_eq
-- name    : GlobalTheory.NormalCore.pv_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:22:02.138457+00:00
-- url     : https://prove2.me/theorems/802e8d28-ff50-5190-a420-f8a2809de592
-- title:
--   Normal Core: pv eq
-- statement:
--   The Normal Core construction uses the pv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L36-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L36-L43

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.pv_eq {n d : ℕ} (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ) {B₁ B₂ : Set (Matrix (Fin n) (Fin d) k)}
    (Ψ₁ Ψ₂ : fullRk k n d) (h₁ : Ψ₁.1 = B₁.indicator 1) (h₂ : Ψ₂.1 = B₂.indicator 1) : pv Bf B₁ B₂ = Bf Ψ₁ Ψ₂ := by sorry
