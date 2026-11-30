-- Prove2me | Theorems.hex_7a.hex_aa.Thm_GlobalTheory_DefiniteUnitaryCasimir_sum_squares
-- name    : GlobalTheory.DefiniteUnitaryCasimir.sum_squares
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:44:49.052143+00:00
-- url     : https://prove2.me/theorems/7aaa80ac-a162-5102-8494-1a0dacfe74f5
-- title:
--   Definite Unitary Casimir: sum squares
-- statement:
--   The Definite Unitary Casimir construction uses the sum squares property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L108-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L108-L124

import Mathlib
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRep
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_46.hex_e5.Def_Formalism_FormalDegreeBessel_StatementG
import Definitions.hex_d5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuadraticGelfandInvariantEqNegSumSqDefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory GlobalTheory.DefiniteUnitaryCasimir
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.UnitaryLieComplexification
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.DefiniteUnitaryCasimir.sum_squares {A : Type} [Ring A] [Algebra ℂ A] (F : Fin n → Fin n → A) :
    ∑ a, ∑ b, F a b * F b a =
      -∑ a, ∑ b, (((1 / 2 : ℂ) • (F a b - F b a)) * ((1 / 2 : ℂ) • (F a b - F b a)) +
        ((1 / (2 * Complex.I) : ℂ) • (F a b + F b a)) * ((1 / (2 * Complex.I) : ℂ) • (F a b + F b a))) := by sorry
