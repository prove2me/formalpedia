-- Prove2me | Theorems.hex_49.hex_65.Thm_GlobalTheory_CuspDbl_removable_param
-- name    : GlobalTheory.CuspDbl.removable_param
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:28:21.279077+00:00
-- url     : https://prove2.me/theorems/4965428b-cd3c-5f6a-9a8b-b5c77b8093cf
-- title:
--   Cusp Dbl: removable param
-- statement:
--   The Cusp Dbl construction uses the removable param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtLeTwoMulQht.lean#L20-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHtLeTwoMulQht.lean#L20-L61

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_3f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegFamConst
import Definitions.hex_84.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelEisensteinDoubled_03f092312831c73b
import Definitions.hex_25.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelWeilAnisotropicHermitian_e6c9af4f652c6ec5
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicHeightBlockDiagonalEmbeddingLeMul
import Definitions.hex_c0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHtLeTwoMulQht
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.CuspDbl
open Metric

theorem GlobalTheory.CuspDbl.removable_param {Y : Type} [TopologicalSpace Y] {G H : ℂ → Y → ℂ} {s₀ : ℂ} {r : ℝ} {k : ℕ} {B : Y → ℝ} (hr : 0 < r)
    (hGH : ∀ s ∈ ball s₀ r, s ≠ s₀ → ∀ y, H s y = (s - s₀) ^ k * G s y)
    (hd : ∀ y, DifferentiableOn ℂ (fun s => H s y) (ball s₀ r))
    (hc : ContinuousOn (fun x : ℂ × Y => H x.1 x.2) (ball s₀ r ×ˢ Set.univ))
    (hB : ∀ s ∈ ball s₀ r, ∀ y, ‖H s y‖ ≤ B y) (h₀ : ∀ y, ContinuousAt (fun s => G s y) s₀) :
    (∀ y, DifferentiableOn ℂ (fun s => G s y) (ball s₀ r)) ∧ (∀ s ∈ ball s₀ (r / 2), Continuous (G s)) ∧
      ∀ s ∈ ball s₀ (r / 2), ∀ y, ‖G s y‖ ≤ B y / (r / 2) ^ k := by sorry
