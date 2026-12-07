-- Prove2me | Theorems.hex_82.hex_08.Thm_GlobalTheory_ConePure_exists_iter
-- name    : GlobalTheory.ConePure.exists_iter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:06.204146+00:00
-- url     : https://prove2.me/theorems/8208be9a-deed-50f6-ba4d-ab3fceba1c59
-- title:
--   Cone Pure: exists iter
-- statement:
--   The Cone Pure construction uses the exists iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarUnfolding.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarUnfolding.lean#L40-L49

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_50.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegral
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteParts
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_ec.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenTripleStatement
import Definitions.hex_e0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarEigenStatement
import Definitions.hex_90.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerHaarUnfolding
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConePure
open scoped SchwartzMap
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {T : Type} [MeasurableSpace T]
  {μ : Measure T}

theorem GlobalTheory.ConePure.exists_iter {S : Type} [MeasurableSpace S] {ν : Measure S} [IsFiniteMeasure ν] (f : S → T → 𝓢(V, ℂ))
    (hm : ∀ s y, AEStronglyMeasurable (fun t => f s t y) μ)
    (hm' : ∀ y, AEStronglyMeasurable (fun s => ∫ t, f s t y ∂μ) ν)
    (hb : ∀ k n, ∃ b : T → ℝ, Integrable b μ ∧ ∀ s t, SchwartzMap.seminorm ℂ k n (f s t) ≤ b t) :
    ∃ g : 𝓢(V, ℂ), ∀ y, g y = ∫ s, ∫ t, f s t y ∂μ ∂ν := by sorry
