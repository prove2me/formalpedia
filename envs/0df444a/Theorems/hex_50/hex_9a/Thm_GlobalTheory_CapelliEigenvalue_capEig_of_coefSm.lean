-- Prove2me | Theorems.hex_50.hex_9a.Thm_GlobalTheory_CapelliEigenvalue_capEig_of_coefSm
-- name    : GlobalTheory.CapelliEigenvalue.capEig_of_coefSm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:02.140685+00:00
-- url     : https://prove2.me/theorems/509a984a-12a9-5dfb-bcf0-5b5264e39572
-- title:
--   Capelli Eigenvalue: cap Eig of coef Sm
-- statement:
--   The Capelli Eigenvalue construction uses the cap Eig of coef Sm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliEigenvalueKFiniteDiscreteSeriesCoeff.lean#L59-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CapelliEigenvalueKFiniteDiscreteSeriesCoeff.lean#L59-L98

import Mathlib
import Definitions.hex_a3.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_Smooth
import Definitions.hex_ee.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliTransportUnitaryConjStatement
import Definitions.hex_11.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorOnUnitaryCoefficientEqDerivedStatement
import Definitions.hex_c1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliOperatorUnitaryGroupLocalStatement
import Definitions.hex_af.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CapelliEigenvalueKFiniteDiscreteSeriesCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PI.UpqRep
open GlobalTheory GlobalTheory.CapelliEigenvalue
open PI.UnitaryGroupMassFormula.CapelliEig

theorem GlobalTheory.CapelliEigenvalue.capEig_of_coefSm (hL : Loc) (hC : CoefSm) (hK : PI.KFinSmooth) : PI.CapelliEig.CapEig := by sorry
