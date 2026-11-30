-- Prove2me | Theorems.hex_ac.hex_10.Thm_GlobalTheory_MinorBound_sum_coeff_monomial
-- name    : GlobalTheory.MinorBound.sum_coeff_monomial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:51:42.213241+00:00
-- url     : https://prove2.me/theorems/ac1029c2-4a6f-5581-a3c2-689a238078f0
-- title:
--   Minor Bound: sum coeff monomial
-- statement:
--   The Minor Bound construction uses the sum coeff monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumCoeffMonomial.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumCoeffMonomial.lean#L20-L31

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_a8.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowthStatement
import Definitions.hex_d0.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumCoeffMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.MinorBound

theorem GlobalTheory.MinorBound.sum_coeff_monomial {σ : Type} (w : (σ →₀ ℕ) → ℂ) :
    ∃ L : MvPolynomial σ ℂ →ₗ[ℂ] ℂ, (∀ α c, L (MvPolynomial.monomial α c) = c * w α) ∧
      ∀ P, L P = ∑ α ∈ P.support, MvPolynomial.coeff α P * w α := by sorry
