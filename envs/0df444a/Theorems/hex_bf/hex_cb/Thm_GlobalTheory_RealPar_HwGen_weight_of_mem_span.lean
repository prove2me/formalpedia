-- Prove2me | Theorems.hex_bf.hex_cb.Thm_GlobalTheory_RealPar_HwGen_weight_of_mem_span
-- name    : GlobalTheory.RealPar.HwGen.weight_of_mem_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:28:41.62205+00:00
-- url     : https://prove2.me/theorems/bfcbdb3f-1283-5bf1-a100-8b24d617a668
-- title:
--   Hw Gen: weight of mem span
-- statement:
--   The Hw Gen construction uses the weight of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean#L13-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HighestWeightGeneratedWeightsBelow.lean#L13-L61

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_46.hex_40.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HighestWeightGeneratedWeightsBelow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.HwGen

theorem GlobalTheory.RealPar.HwGen.weight_of_mem_span {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] (H : ι → Module.End ℂ V)
    (m : κ → V) (χ : κ → ι → ℂ) (hm : ∀ k a, H a (m k) = χ k a • m k) (ν : ι → ℂ) (w : V)
    (hw : w ∈ Submodule.span ℂ (Set.range m)) (h0 : w ≠ 0) (hν : ∀ a, H a w = ν a • w) :
    ∃ k, χ k = ν := by sorry
