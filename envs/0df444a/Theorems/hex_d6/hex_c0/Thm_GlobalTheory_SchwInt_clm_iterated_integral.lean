-- Prove2me | Theorems.hex_d6.hex_c0.Thm_GlobalTheory_SchwInt_clm_iterated_integral
-- name    : GlobalTheory.SchwInt.clm_iterated_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:31:35.869546+00:00
-- url     : https://prove2.me/theorems/d6c062f7-d4b6-5230-9f4e-d11ac9eb3d19
-- title:
--   Schw Int: clm iterated integral
-- statement:
--   The Schw Int construction uses the clm iterated integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedDoubleIntegral.lean#L15-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedDoubleIntegral.lean#L15-L39

import Mathlib
import Definitions.hex_61.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousIteratedFDerivApply
import Definitions.hex_b4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivIntegralSchwartzStatement
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralEqOfDerivsStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_01.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegral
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
open Classical
open GlobalTheory GlobalTheory.SchwInt

theorem GlobalTheory.SchwInt.clm_iterated_integral : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α β : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    (μa : Measure α) (μb : Measure β) [IsFiniteMeasureOnCompacts μa] [IsFiniteMeasureOnCompacts μb] [SFinite μa] [SFinite μb]
    (g : α → β → SchwartzMap V ℂ) (hg : Continuous (Function.uncurry g))
    (C : Set (α × β)) (hC : IsCompact C) (h0 : ∀ p ∉ C, g p.1 p.2 = 0)
    (S : SchwartzMap V ℂ) (hS : ∀ y, S y = ∫ a, ∫ b, g a b y ∂μb ∂μa) (l : SchwartzMap V ℂ →L[ℂ] ℂ),
    l S = ∫ a, ∫ b, l (g a b) ∂μb ∂μa := by sorry
