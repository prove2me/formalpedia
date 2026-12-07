-- Prove2me | Theorems.hex_d5.hex_d8.Thm_GlobalTheory_T_fullRank_form_linear_extension
-- name    : GlobalTheory.T.fullRank_form_linear_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:54:39.540251+00:00
-- url     : https://prove2.me/theorems/d5d8ac6f-f5ca-596d-a984-c0b9dee97595
-- title:
--   T: full Rank form linear extension
-- statement:
--   The T construction uses the full Rank form linear extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankFormLinearExtensionStatement.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankFormLinearExtensionStatement.lean#L13-L20

import Mathlib
import Definitions.hex_fb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankFormLinearExtension
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_20.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankFormLinearExtensionStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fullRank_form_linear_extension : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ)
    (F : (Matrix (Fin n) (Fin d) k → ℂ) → Matrix (Fin n) (Fin d) k → ℂ)
    (Bf : GlobalTheory.FullRankCoinv.fullRk k n d →ₗ[ℂ] GlobalTheory.FullRankCoinv.fullRk k n d →ₗ⋆[ℂ] ℂ),
    (∀ Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ Ψ' ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ c : ℂ, F (c • Ψ + Ψ') = c • F Ψ + F Ψ') →
    (∀ Ψ₁ Ψ₂ : GlobalTheory.FullRankCoinv.fullRk k n d, (∀ Y, Ψ₂.1 Y ≠ 0 → F Ψ₁.1 Y = 0) → Bf Ψ₁ Ψ₂ = 0) →
    ∃ Λ : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ₁ Ψ₂ : GlobalTheory.FullRankCoinv.fullRk k n d,
      Bf Ψ₁ Ψ₂ = Λ (fun Y => F Ψ₁.1 Y * (starRingEnd ℂ) (Ψ₂.1 Y)) := by sorry
