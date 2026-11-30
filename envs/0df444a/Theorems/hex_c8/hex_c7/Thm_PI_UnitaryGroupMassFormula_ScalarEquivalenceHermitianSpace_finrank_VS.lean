-- Prove2me | Theorems.hex_c8.hex_c7.Thm_PI_UnitaryGroupMassFormula_ScalarEquivalenceHermitianSpace_finrank_VS
-- name    : PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.finrank_VS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:09:08.335747+00:00
-- url     : https://prove2.me/theorems/c8c77e2c-0bf3-4157-808f-0dde37889ef6
-- title:
--   Scalar Equivalence Hermitian Space: finrank VS
-- statement:
--   The Scalar Equivalence Hermitian Space construction uses the finrank VS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGenerators/ScalarEquivOfGen.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ScalarEquivalenceGenerators/ScalarEquivOfGen.lean#L14-L21

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.ScalPairs
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.finrank_VS (D : D7) : finrank D.host.E (VS D).V = D.R.k + 2 * D.R.rS + 1 := by sorry
