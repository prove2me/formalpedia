-- Prove2me | Theorems.hex_c2.hex_19.Thm_GlobalTheory_Vacuum_Parity_int_two
-- name    : GlobalTheory.Vacuum.Parity.int_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:17:12.080647+00:00
-- url     : https://prove2.me/theorems/c219ac5d-2ea6-5194-b322-018b792d4425
-- title:
--   Parity: int two
-- statement:
--   The Parity construction uses the int two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmQuadraticFormEqAlternatingForm.lean#L19-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmQuadraticFormEqAlternatingForm.lean#L19-L38

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_9a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeCovolumePosAndSelfDual
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_78.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmQuadraticFormEqAlternatingForm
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
open GlobalTheory GlobalTheory.Vacuum GlobalTheory.Vacuum.Parity

theorem GlobalTheory.Vacuum.Parity.int_two (a b c f r s p q n e : ℤ) (he : e * e = 1) (h1 : a * a + b * c = a - 2 * n) (h2 : a * b + b * f = b)
    (h3 : c * a + f * c = c) (h4 : c * b + f * f = f - 2 * n)
    (h5 : ¬ (Even (r * a + s * c) ∧ Even (r * b + s * f)))
    (h6 : ¬ (Even (r - (r * a + s * c)) ∧ Even (s - (r * b + s * f)))) :
    Even (e * ((p * b + q * f) * p - (p * a + q * c) * q) + e * (q * r - p * s)) ↔ Even p ∧ Even q := by sorry
