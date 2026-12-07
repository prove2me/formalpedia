-- Prove2me | Theorems.hex_9e.hex_26.Thm_GlobalTheory_T_integral_schwartz_family_mem_space
-- name    : GlobalTheory.T.integral_schwartz_family_mem_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:49.312711+00:00
-- url     : https://prove2.me/theorems/9e263e99-a855-53c5-9970-5bee35a2c6e9
-- title:
--   T: integral schwartz family mem space
-- statement:
--   The T construction uses the integral schwartz family mem space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSchwartzFamilyMemSpaceStatement.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralSchwartzFamilyMemSpaceStatement.lean#L16-L22

import Mathlib
import Definitions.hex_e0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSchwartzFamilyMemSpace
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_dc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralSchwartzFamilyMemSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_schwartz_family_mem_space : ∀ {D Ω₁ Ω₂ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (m₁ : Measure Ω₁) (m₂ : Measure Ω₂) [IsFiniteMeasure m₁] [SFinite m₂] (V : Submodule ℂ (SchwartzMap D ℂ)),
    FiniteDimensional ℂ V → ∀ G : Ω₁ → Ω₂ → SchwartzMap D ℂ, (∀ k l, G k l ∈ V) →
    (∀ y, StronglyMeasurable (Function.uncurry fun k l => iteratedFDeriv ℝ 0 (⇑(G k l)) y)) →
    (∃ (C : ℝ) (w : Ω₂ → ℝ), Integrable w m₂ ∧ ∀ k l, SchwartzMap.seminorm ℂ 0 0 (G k l) ≤ C * w l) →
    ∃ g ∈ V, ⇑g = fun y => ∫ k, ∫ l, G k l y ∂m₂ ∂m₁ := by sorry
