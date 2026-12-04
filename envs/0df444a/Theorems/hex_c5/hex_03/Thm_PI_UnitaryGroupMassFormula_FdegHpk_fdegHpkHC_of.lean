-- Prove2me | Theorems.hex_c5.hex_03.Thm_PI_UnitaryGroupMassFormula_FdegHpk_fdegHpkHC_of
-- name    : PI.UnitaryGroupMassFormula.FdegHpk.fdegHpkHC_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:51.400988+00:00
-- url     : https://prove2.me/theorems/c5034d81-9dc9-5218-a420-76cf52f50167
-- title:
--   Fdeg Hpk: fdeg Hpk HC of
-- statement:
--   The Fdeg Hpk construction uses the fdeg Hpk HC of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L113-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L113-L148

import Mathlib
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
import Definitions.hex_f5.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselSquareIntegrable_SchurHpk
import Definitions.hex_61.hex_05.Def_Formalism_PeriodIntegrals_HCFdeg
import Definitions.hex_55.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeScaling_FdegScaleOf
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.FdegHpk
open PI.UpqRep
variable {n : ℕ}

theorem PI.UnitaryGroupMassFormula.FdegHpk.fdegHpkHC_of (hHC : PI.HCFdeg) : Formalism.FourierDecayAlt.P.CutBP.Jmu.FdegHpkHC := by sorry
