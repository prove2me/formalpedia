-- Prove2me | Theorems.hex_8b.hex_60.Thm_GlobalTheory_FullRankCoinv_LeftScale_left_scale
-- name    : GlobalTheory.FullRankCoinv.LeftScale.left_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:50:53.993162+00:00
-- url     : https://prove2.me/theorems/8b60cdc0-1d46-57c5-b7b7-70ecd3137782
-- title:
--   Left Scale: left scale
-- statement:
--   The Left Scale construction uses the left scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiInvariantFunctionalDetPower.lean#L86-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiInvariantFunctionalDetPower.lean#L86-L105

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_9a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqMulMatIntOrbO
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInvariantFunctionalDetPower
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
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.FullRankCoinv.LeftScale.left_scale : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ), n < d →
    ∀ Λ : (Matrix (Fin n) (Fin d) k → ℂ) →ₗ[ℂ] ℂ,
      (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ φ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
        (m : ℂ) * Λ (fun Y => φ (Y * h.1)) = Λ φ) →
      ∀ (g : GL (Fin n) k), ∀ φ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
        GlobalTheory.SplitFlip.apow (GlobalTheory.SplitFlip.gdet g) (d : ℂ) * Λ (fun Y => φ ((g.1)ᵀ * Y)) = Λ φ := by sorry
