-- Prove2me | Theorems.hex_91.hex_e2.Thm_PI_UnitaryGroupMassFormula_FdegHpk_muG_conj
-- name    : PI.UnitaryGroupMassFormula.FdegHpk.muG_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:51.096968+00:00
-- url     : https://prove2.me/theorems/91e29a41-f372-53cf-be70-5bed1100f419
-- title:
--   Fdeg Hpk: mu G conj
-- statement:
--   The Fdeg Hpk construction uses the mu G conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L86-L90

import Mathlib
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
import Definitions.hex_f5.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BesselSquareIntegrable_SchurHpk
import Definitions.hex_61.hex_05.Def_Formalism_PeriodIntegrals_HCFdeg
import Definitions.hex_55.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeScaling_FdegScaleOf
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_5b.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianFormalDegree_VUnitInvVal
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map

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

theorem PI.UnitaryGroupMassFormula.FdegHpk.muG_conj (ε : Fin n → Bool) (v : UJ ε) : (muG ε).map (fun g => v * g * v⁻¹) = muG ε := by sorry
