-- Prove2me | Theorems.hex_bd.hex_ba.Thm_GlobalTheory_DefiniteUnitaryCasimir_casimir_conj
-- name    : GlobalTheory.DefiniteUnitaryCasimir.casimir_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:16:23.043972+00:00
-- url     : https://prove2.me/theorems/bdba8190-91ca-5fb0-b262-371ec50bcdae
-- title:
--   Definite Unitary Casimir: casimir conj
-- statement:
--   The Definite Unitary Casimir construction uses the casimir conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L79-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L79-L89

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

theorem GlobalTheory.DefiniteUnitaryCasimir.casimir_conj {A : Type} [Ring A] [Algebra ℂ A] (R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A)
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B.det) :
    ∑ a, ∑ b, R (single a b 1) * R (single b a 1) =
      ∑ a, ∑ b, R (B⁻¹ * single a b 1 * B) * R (B⁻¹ * single b a 1 * B) := by sorry
