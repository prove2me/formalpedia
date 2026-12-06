-- Prove2me | Theorems.hex_84.hex_03.Thm_GlobalTheory_ThK_UnipInv_average_mul_left
-- name    : GlobalTheory.ThK.UnipInv.average_mul_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:07:34.14286+00:00
-- url     : https://prove2.me/theorems/8403e2e0-1227-5c83-9a3b-f43211c5d12f
-- title:
--   Unip Inv: average mul left
-- statement:
--   The Unip Inv construction uses the average mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L59-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermLeftUnipotentInvariant.lean#L59-L69

import Mathlib
import Definitions.hex_57.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilOne
import Definitions.hex_79.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLeftUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.RealK GlobalTheory.ThK.StepK
open MeasureTheory
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipInv

theorem GlobalTheory.ThK.UnipInv.average_mul_left {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (U Γ : Subgroup G) (μ : Measure U) (𝓕 : Set U) (hμ : μ.IsHaarMeasure)
    (hF : IsFundamentalDomain (Γ.subgroupOf U) 𝓕 μ) (h1 : μ 𝓕 = 1) (f c : G → ℂ)
    (hc : ∀ (μ : Measure U) (𝓕 : Set U), μ.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf U) 𝓕 μ → μ 𝓕 = 1 →
      ∀ h, c h = ∫ u in 𝓕, f (u.1 * h) ∂μ) (u : G) (hu : u ∈ U) (h : G) : c (u * h) = c h := by sorry
