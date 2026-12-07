-- Prove2me | Theorems.hex_4a.hex_a8.Thm_GlobalTheory_FullRankCoinv_smallF_mul_conj_mem_fullRk
-- name    : GlobalTheory.FullRankCoinv.smallF_mul_conj_mem_fullRk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:35:43.383616+00:00
-- url     : https://prove2.me/theorems/4aa895de-b29c-5240-9077-ad978b04b5cb
-- title:
--   Full Rank Coinv: small F mul conj mem full Rk
-- statement:
--   The Full Rank Coinv construction uses the small F mul conj mem full Rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallFConjProductMemFullRank.lean#L15-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallFConjProductMemFullRank.lean#L15-L67

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_ec.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankCoinvariantInducedIso
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Definitions.hex_ea.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankZetaSurjective
import Definitions.hex_4d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRank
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
open GlobalTheory GlobalTheory.FullRankCoinv

theorem GlobalTheory.FullRankCoinv.smallF_mul_conj_mem_fullRk : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    (n d : ℕ) (ν : kˣ →* ℂˣ), n ≤ d → GlobalTheory.SmGL.IsSmoothChar ν →
    ∀ Ψ₁ ∈ GlobalTheory.FullRankCoinv.fullRk k n d, ∀ Ψ₂ ∈ GlobalTheory.FullRankCoinv.fullRk k n d,
      (fun Y => GlobalTheory.SplitFlip.smallF (GlobalTheory.SplitFlip.haarVol (GlobalTheory.SplitWeil.KO k (Fin n))) ν Ψ₁ Y * (starRingEnd ℂ) (Ψ₂ Y))
        ∈ GlobalTheory.FullRankCoinv.fullRk k n d := by sorry
