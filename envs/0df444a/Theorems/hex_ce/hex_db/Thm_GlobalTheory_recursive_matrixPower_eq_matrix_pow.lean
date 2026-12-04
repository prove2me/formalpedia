-- Prove2me | Theorems.hex_ce.hex_db.Thm_GlobalTheory_recursive_matrixPower_eq_matrix_pow
-- name    : GlobalTheory.recursive_matrixPower_eq_matrix_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:06.156759+00:00
-- url     : https://prove2.me/theorems/cedb5f8f-cc35-594d-a57a-91eac33baa4f
-- title:
--   Global Theory: recursive matrix Power eq matrix pow
-- statement:
--   The Global Theory construction uses the recursive matrix Power eq matrix pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GelfandTraceConjInvertibleScalarMatrix.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GelfandTraceConjInvertibleScalarMatrix.lean#L11-L20

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandTraceConjInvertibleScalarMatrix
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open GlobalTheory

theorem GlobalTheory.recursive_matrixPower_eq_matrix_pow {A : Type} [Ring A] {n : ℕ} (E : Fin n → Fin n → A) (k : ℕ) :
    Matrix.of (Formalism.REAL.epow E k) = (Matrix.of E) ^ k := by sorry
