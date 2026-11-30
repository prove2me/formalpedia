-- Prove2me | Theorems.hex_91.hex_f3.Thm_GlobalTheory_SigmaConj_exists_poly
-- name    : GlobalTheory.SigmaConj.exists_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:51.252126+00:00
-- url     : https://prove2.me/theorems/91f363ad-63f3-5907-87de-6bed7ef9c8d7
-- title:
--   Sigma Conj: exists poly
-- statement:
--   The Sigma Conj construction uses the exists poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L441-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaloisTaylorSeriesCanonicalOddThetaAll.lean#L441-L465

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_11.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsMulEqPolynomialWeierstrassP
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_81.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Topology
open Filter
noncomputable section
open GlobalTheory GlobalTheory.SigmaConj
variable (L : PeriodPair)
variable {L} {f : ℂ → ℂ} {k α : ℂ} {N : ℕ}

theorem GlobalTheory.SigmaConj.exists_poly (hf : Differentiable ℂ f) (h0 : ∀ z, f z = 0 ↔ z ∈ L.lattice)
    (ho : ∀ z, f (-z) = -f z)
    (hp : ∀ ω ∈ L.lattice, ∀ z, f (z + ω) ^ 2 =
      f z ^ 2 * Complex.exp (k * (2 * z + ω) * (starRingEnd ℂ) ω))
    (hα : α * (starRingEnd ℂ) α = N) (hL : ∀ ω ∈ L.lattice, α * ω ∈ L.lattice) :
    ∃ (m : ℕ) (q : ℕ → ℂ), ∀ z ∉ L.lattice, f (α * z) ^ 2 =
      f z ^ (2 * N) * ∑ j ∈ Finset.range (m + 1), q j * L.weierstrassP z ^ j := by sorry
