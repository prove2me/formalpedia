-- Prove2me | Theorems.hex_60.hex_9e.Thm_GlobalTheory_FullRankPair_pair_normal_form
-- name    : GlobalTheory.FullRankPair.pair_normal_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:31.224001+00:00
-- url     : https://prove2.me/theorems/609e0507-d0bd-504b-a860-62623c660a39
-- title:
--   Full Rank Pair: pair normal form
-- statement:
--   The Full Rank Pair construction uses the pair normal form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean#L116-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormValuation.lean#L116-L208

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormValuation
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
open GlobalTheory.FullRankPair

theorem GlobalTheory.FullRankPair.pair_normal_form : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (Y₁ Y₂ : Matrix (Fin n) (Fin d) k), Y₁.rank = n → Y₂.rank = n →
    (∀ a : GL (Fin n) k, Y₁ ≠ a.1 * Y₂) →
    ∃ (i₀ : Fin n) (j₀ : Fin d) (g : GL (Fin n) k) (h : GL (Fin d) k),
      (∀ i j, ValuativeRel.valuation k (((g.1)ᵀ * Y₁ * h.1) i j) ≤ 1) ∧
      (∀ j, ((g.1)ᵀ * Y₁ * h.1) i₀ j = if j = j₀ then 1 else 0) ∧
      (∀ i, i ≠ i₀ → ((g.1)ᵀ * Y₁ * h.1) i j₀ = 0) ∧ (∀ i, (Y₂ * h.1) i j₀ = 0) ∧
      ∃ S : Matrix (Fin d) (Fin n) k, (∀ j i, ValuativeRel.valuation k (S j i) ≤ 1) ∧ (∀ i, S j₀ i = 0) ∧
        Y₂ * h.1 * S = 1 := by sorry
