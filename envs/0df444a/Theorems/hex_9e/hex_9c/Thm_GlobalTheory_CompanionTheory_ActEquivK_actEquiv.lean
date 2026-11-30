-- Prove2me | Theorems.hex_9e.hex_9c.Thm_GlobalTheory_CompanionTheory_ActEquivK_actEquiv
-- name    : GlobalTheory.CompanionTheory.ActEquivK.actEquiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:59:24.911663+00:00
-- url     : https://prove2.me/theorems/9e9c8984-b46d-5142-b358-4a49b6e2d566
-- title:
--   Act Equiv K: act Equiv
-- statement:
--   The Act Equiv K construction uses the act Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ActionEquivarianceStatement.lean#L172-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ActionEquivarianceStatement.lean#L172-L215

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_ec.hex_1d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_ConjugatedGeneratorGlRelation
import Definitions.hex_f5.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActionEquivarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ActEquivK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.CompanionTheory.ActEquivK.actEquiv : ActEquiv := by sorry
