-- Prove2me | Theorems.hex_77.hex_9d.Thm_GlobalTheory_ArchWeilCont_seminorm_bounded
-- name    : GlobalTheory.ArchWeilCont.seminorm_bounded
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:12:49.001695+00:00
-- url     : https://prove2.me/theorems/779dc55c-01fa-5564-8282-2d890031625f
-- title:
--   Arch Weil Cont: seminorm bounded
-- statement:
--   The Arch Weil Cont construction uses the seminorm bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProduct.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigALocalPartProduct.lean#L22-L27

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionMapsSchwartz
import Definitions.hex_c9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartProduct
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchWeilCont

theorem GlobalTheory.ArchWeilCont.seminorm_bounded {V : Type} [AddCommGroup V] [Module ℂ V] (p : Seminorm ℂ V) {ι : Type} (x : ι → V)
    (h : ∀ (T : V →ₗ[ℂ] ℂ) (c : ℝ), 0 ≤ c → (∀ v, ‖T v‖ ≤ c * p v) → ∃ C, ∀ i, ‖T (x i)‖ ≤ C) :
    ∃ C, ∀ i, p (x i) ≤ C := by sorry
