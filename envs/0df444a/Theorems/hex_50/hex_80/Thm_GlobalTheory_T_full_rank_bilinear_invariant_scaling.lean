-- Prove2me | Theorems.hex_50.hex_80.Thm_GlobalTheory_T_full_rank_bilinear_invariant_scaling
-- name    : GlobalTheory.T.full_rank_bilinear_invariant_scaling
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:14:10.379147+00:00
-- url     : https://prove2.me/theorems/508044f9-071d-5ace-b44d-6c5e466529e0
-- title:
--   T: full rank bilinear invariant scaling
-- statement:
--   The T construction uses the full rank bilinear invariant scaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBilinearInvariantScalingStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBilinearInvariantScalingStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScaling
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_43.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScalingStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.full_rank_bilinear_invariant_scaling : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν : kˣ →* ℂˣ) (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ), (∀ (g : GL (Fin n) k) (Ψ₁ Ψ₁' Ψ₂ : fullRk k n d), Ψ₁'.1 = lact ν g Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) → (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ Ψ₁ Ψ₁' Ψ₂ Ψ₂' : fullRk k n d, Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) → ∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (B₁ B₂ : Set (Matrix (Fin n) (Fin d) k)), ∃ r : ℝ, 0 < r ∧ pv Bf {Y | (g.1)ᵀ * Y * h.1 ∈ B₁} {Y | Y * h.1 ∈ B₂} = (r : ℂ) * ((ν (gdet g) : ℂ) * apow (gdet g) ((d : ℂ) / 2))⁻¹ * pv Bf B₁ B₂ := by sorry
