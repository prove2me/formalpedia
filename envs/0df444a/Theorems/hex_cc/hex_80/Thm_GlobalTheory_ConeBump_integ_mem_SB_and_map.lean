-- Prove2me | Theorems.hex_cc.hex_80.Thm_GlobalTheory_ConeBump_integ_mem_SB_and_map
-- name    : GlobalTheory.ConeBump.integ_mem_SB_and_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:58.863916+00:00
-- url     : https://prove2.me/theorems/cc80807c-1f7f-5ff2-833f-5b91e7a6a3cf
-- title:
--   Cone Bump: integ mem SB and map
-- statement:
--   The Cone Bump construction uses the integ mem SB and map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantSchwartzIntegral.lean#L35-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyConstantSchwartzIntegral.lean#L35-L129

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_b2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSchwartzIntegral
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
open GlobalTheory GlobalTheory.ConeBump

theorem GlobalTheory.ConeBump.integ_mem_SB_and_map : ∀ {P Q Y : Type} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] [TopologicalSpace Y]
    (μP : Measure P) [IsFiniteMeasure μP] (μQ : Measure Q) [IsFiniteMeasureOnCompacts μQ] (f : P → Q → Y → ℂ)
    (g : Q → ℂ) (C : Set Q), IsCompact C → IsLocallyConstant (Function.uncurry f) → (∀ p q, f p q ∈ SB Y) →
    (∀ p q, q ∉ C → f p q = 0) → Continuous g → ∀ L : (Y → ℂ) → ℂ,
    (∀ a ∈ SB Y, ∀ a' ∈ SB Y, L (a + a') = L a + L a') → (∀ (c : ℂ), ∀ a ∈ SB Y, L (c • a) = c * L a) →
    (fun y => ∫ p, ∫ q, f p q y * g q ∂μQ ∂μP) ∈ SB Y ∧
      L (fun y => ∫ p, ∫ q, f p q y * g q ∂μQ ∂μP) = ∫ p, ∫ q, L (f p q) * g q ∂μQ ∂μP := by sorry
