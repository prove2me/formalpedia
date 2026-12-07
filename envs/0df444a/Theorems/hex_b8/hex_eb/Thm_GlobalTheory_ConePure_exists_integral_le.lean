-- Prove2me | Theorems.hex_b8.hex_eb.Thm_GlobalTheory_ConePure_exists_integral_le
-- name    : GlobalTheory.ConePure.exists_integral_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:04.37286+00:00
-- url     : https://prove2.me/theorems/b8ebafac-68d8-558a-a05f-37bdfe7434b2
-- title:
--   Cone Pure: exists integral le
-- statement:
--   The Cone Pure construction uses the exists integral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarUnfolding.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerHaarUnfolding.lean#L27-L38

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

theorem GlobalTheory.ConePure.exists_integral_le (f : T → 𝓢(V, ℂ)) (hm : ∀ y, AEStronglyMeasurable (fun t => f t y) μ) (b : ℕ → ℕ → T → ℝ)
    (hbi : ∀ k n, Integrable (b k n) μ) (hb : ∀ k n t, SchwartzMap.seminorm ℂ k n (f t) ≤ b k n t) :
    ∃ g : 𝓢(V, ℂ), (∀ y, g y = ∫ t, f t y ∂μ) ∧ ∀ k n, SchwartzMap.seminorm ℂ k n g ≤ ∫ t, b k n t ∂μ := by sorry
