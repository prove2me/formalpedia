-- Prove2me | Theorems.hex_68.hex_84.Thm_GlobalTheory_RootSumWeights_RegularPairCommutatorLemmas_commComm_tmul
-- name    : GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.commComm_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T17:48:32.108989+00:00
-- url     : https://prove2.me/theorems/68842eb8-484b-5b0f-8a5e-9dcfd98e435e
-- title:
--   Regular Pair Commutator Lemmas: comm Comm tmul
-- statement:
--   The Regular Pair Commutator Lemmas construction uses the comm Comm tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyManyMarkedClassesTermDegreeOne.lean#L40-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitelyManyMarkedClassesTermDegreeOne.lean#L40-L82

import Mathlib
import Definitions.hex_3a.hex_49.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMarkedPairClassesDegreeOneTermNeZeroStatement
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyLeBaseChange
import Definitions.hex_f7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitelyManyMarkedClassesTermDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.RootSumWeights GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.RootSumWeights.RegularPairCommutatorLemmas.commComm_tmul (G : HTGroup p) (K : Type) [Field K] [Algebra ℚ K] (γ : G.C)
    (hsep : (minpoly G.F γ).Separable) (hdeg : (minpoly G.F γ).natDegree = G.n) :
    ∀ a b : K ⊗[ℚ] G.C, Commute a ((1 : K) ⊗ₜ γ) → Commute b ((1 : K) ⊗ₜ γ) → Commute a b := by sorry
