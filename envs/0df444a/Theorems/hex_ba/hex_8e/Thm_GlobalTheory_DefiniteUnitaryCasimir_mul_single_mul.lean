-- Prove2me | Theorems.hex_ba.hex_8e.Thm_GlobalTheory_DefiniteUnitaryCasimir_mul_single_mul
-- name    : GlobalTheory.DefiniteUnitaryCasimir.mul_single_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:44:47.682556+00:00
-- url     : https://prove2.me/theorems/ba8e287b-3fcd-5bee-8fa2-dc3d8e628c76
-- title:
--   Definite Unitary Casimir: mul single mul
-- statement:
--   The Definite Unitary Casimir construction uses the mul single mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/QuadraticGelfandInvariantEqNegSumSqDefinite.lean#L60-L66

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

theorem GlobalTheory.DefiniteUnitaryCasimir.mul_single_mul (U V : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    U * single a b (1 : ℂ) * V = ∑ c, ∑ d, (U c a * V b d) • single c d (1 : ℂ) := by sorry
