-- Prove2me | Theorems.hex_cb.hex_82.Thm_GlobalTheory_SubschemeIntegral_fromSpec_mem_support
-- name    : GlobalTheory.SubschemeIntegral.fromSpec_mem_support
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:53.200632+00:00
-- url     : https://prove2.me/theorems/cb8229fa-c370-40b6-a86c-16177a9aee9d
-- title:
--   Subscheme Integral: from Spec mem support
-- statement:
--   The Subscheme Integral construction uses the from Spec mem support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeCharts.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptySubschemeOfPrimeCharts.lean#L19-L29

import Mathlib
import Definitions.hex_a7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptySubschemeOfPrimeCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct
open GlobalTheory GlobalTheory.SubschemeIntegral

theorem GlobalTheory.SubschemeIntegral.fromSpec_mem_support {Y : Scheme.{0}} (I : Y.IdealSheafData) (U : Y.affineOpens)
    (hU : IsAffineOpen U.1) (P : PrimeSpectrum Γ(Y, U.1)) (h : I.ideal U ≤ P.asIdeal) :
    hU.fromSpec P ∈ (I.support : Set Y) := by sorry
