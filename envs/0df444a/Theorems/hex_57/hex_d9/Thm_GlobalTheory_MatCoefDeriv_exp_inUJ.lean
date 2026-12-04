-- Prove2me | Theorems.hex_57.hex_d9.Thm_GlobalTheory_MatCoefDeriv_exp_inUJ
-- name    : GlobalTheory.MatCoefDeriv.exp_inUJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T04:12:02.536834+00:00
-- url     : https://prove2.me/theorems/57d992dc-2de2-5a24-bdfe-483ae0d21e88
-- title:
--   Mat Coef Deriv: exp in UJ
-- statement:
--   The Mat Coef Deriv construction uses the exp in UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatrixCoefficientDerivativeFormula.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MatrixCoefficientDerivativeFormula.lean#L18-L40

import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.MatCoefDeriv
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.MatCoefDeriv.exp_inUJ {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ GlobalTheory.SmoothGlob.lieSet ε) (t : ℝ) :
    Formalism.REAL.inUJ ε (NormedSpace.exp ((t : ℂ) • X)) := by sorry
