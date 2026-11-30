-- Prove2me | Theorems.hex_75.hex_f3.Thm_GlobalTheory_GLDuality_HighestLine_wide
-- name    : GlobalTheory.GLDuality.HighestLine.wide
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:24.716793+00:00
-- url     : https://prove2.me/theorems/75f39e5b-8055-527f-a738-7967c66fe263
-- title:
--   Highest Line: wide
-- statement:
--   The Highest Line construction uses the wide property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightMapDomain.lean#L62-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeightMapDomain.lean#L62-L106

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_32.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSemisimpleRepresentationTprodOfIsIrreducibleAl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_34.hex_6a.Def_Formalism_GradedWeylDivisibility_FinalB
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightMapDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open Formalism.REAL (fockF)
open scoped DirectSum TensorProduct Kronecker Matrix
open GlobalTheory GlobalTheory.GLDuality GlobalTheory.GLDuality.HighestLine

theorem GlobalTheory.GLDuality.HighestLine.wide {r n : ℕ} (h : r ≤ n) (ν : Fin n → ℕ) (hν : Antitone ν) (h0 : ∀ s : Fin n, r ≤ s.val → ν s = 0)
    (f : MvPolynomial (Fin r × Fin n) ℂ) (hf : f ∈ dualWeyl ℂ r n ν)
    (hk : ∀ a b : Fin r, a < b → ∀ k : ℕ, 1 ≤ k → rowDiv ℂ a b k f = 0) :
    ∃ c : ℂ, f = c • rename (Prod.map id (Fin.castLE h)) (hw ℂ le_rfl fun i => ν (Fin.castLE h i)) := by sorry
