-- Prove2me | Theorems.hex_5a.hex_2e.Thm_GlobalTheory_FirstOrderPoints_derOf_apply
-- name    : GlobalTheory.FirstOrderPoints.derOf_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:44:29.29165+00:00
-- url     : https://prove2.me/theorems/5a2e2191-85e4-4211-9088-9e9f2a00d0c3
-- title:
--   First Order Points: der Of apply
-- statement:
--   The First Order Points construction uses the der Of apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean#L27-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareZeroDeformationFactorsThroughLinear.lean#L27-L29

import Mathlib
import Definitions.hex_16.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareZeroDeformationFactorsThroughLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FirstOrderPoints
open TrivSqZeroExt
variable {R₀ B K : Type} [CommRing R₀] [CommRing B] [Field K] [Algebra R₀ B]
  [Algebra B K] [Algebra R₀ K] [IsScalarTower R₀ B K]

theorem GlobalTheory.FirstOrderPoints.derOf_apply (h : B →+* DualNumber K) (hfst : ∀ b, (h b).fst = algebraMap B K b)
    (hc : ∀ a : R₀, (h (algebraMap R₀ B a)).snd = 0) (b : B) :
    derOf h hfst hc b = (h b).snd := by sorry

attribute [defeq] GlobalTheory.FirstOrderPoints.derOf_apply
