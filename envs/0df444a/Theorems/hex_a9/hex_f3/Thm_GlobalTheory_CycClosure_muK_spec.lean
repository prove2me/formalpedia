-- Prove2me | Theorems.hex_a9.hex_f3.Thm_GlobalTheory_CycClosure_muK_spec
-- name    : GlobalTheory.CycClosure.muK_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:24:53.929925+00:00
-- url     : https://prove2.me/theorems/a9f3e501-0ce3-58ff-8e55-33b94a1eb070
-- title:
--   Cyc Closure: mu K spec
-- statement:
--   The Cyc Closure construction uses the mu K spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCyclotomicUnramifiedCompletedIntegers.lean#L62-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCyclotomicUnramifiedCompletedIntegers.lean#L62-L85

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureAdjoinUnitBallCoeffBoundStatement
import Definitions.hex_73.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CycClosure
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CycClosure.muK_spec (k : ℕ) : FiniteDimensional ℚ_[l] ↥(muK l k) ∧
    ∃ ζ : PadicAlgCl l, IsPrimitiveRoot ζ (l ^ k) ∧ muK l k = IntermediateField.adjoin ℚ_[l] {ζ} := by sorry
