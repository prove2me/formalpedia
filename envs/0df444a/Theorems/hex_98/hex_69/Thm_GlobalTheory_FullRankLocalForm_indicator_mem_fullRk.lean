-- Prove2me | Theorems.hex_98.hex_69.Thm_GlobalTheory_FullRankLocalForm_indicator_mem_fullRk
-- name    : GlobalTheory.FullRankLocalForm.indicator_mem_fullRk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:09.080732+00:00
-- url     : https://prove2.me/theorems/9869c1fe-0889-5da6-8e35-64ea2a1994b1
-- title:
--   Full Rank Local Form: indicator mem full Rk
-- statement:
--   The Full Rank Local Form construction uses the indicator mem full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankFormLinearExtension.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankFormLinearExtension.lean#L12-L30

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_fb.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankFormLinearExtension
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
open GlobalTheory GlobalTheory.FullRankLocalForm

theorem GlobalTheory.FullRankLocalForm.indicator_mem_fullRk {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n d : ℕ} {T : Set (Matrix (Fin n) (Fin d) k)} (hT : IsClopen T)
    {Ψ : Matrix (Fin n) (Fin d) k → ℂ} (hΨ : Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d) :
    T.indicator Ψ ∈ GlobalTheory.FullRankCoinv.fullRk k n d := by sorry
