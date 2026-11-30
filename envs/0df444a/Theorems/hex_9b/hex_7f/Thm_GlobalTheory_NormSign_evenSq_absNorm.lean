-- Prove2me | Theorems.hex_9b.hex_7f.Thm_GlobalTheory_NormSign_evenSq_absNorm
-- name    : GlobalTheory.NormSign.evenSq_absNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:07:29.93718+00:00
-- url     : https://prove2.me/theorems/9b7fd9b6-1697-5251-8237-cd9ac692713a
-- title:
--   Norm Sign: even Sq abs Norm
-- statement:
--   The Norm Sign construction uses the even Sq abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L116-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L116-L146

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem GlobalTheory.NormSign.evenSq_absNorm {q d : ℕ} [Fact d.Prime] (h : HostHyp q d) {E : Type} [Field E] [NumberField E]
    {a b : E} (ha : a ^ 2 = -(q : E)) (hb : b ^ 2 = -(d : E)) (B : Ideal (𝓞 E)) (hB : B ≠ ⊥) :
    EvenSq d (Ideal.absNorm B) := by sorry
