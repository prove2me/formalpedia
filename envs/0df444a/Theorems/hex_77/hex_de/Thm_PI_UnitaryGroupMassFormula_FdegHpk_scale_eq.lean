-- Prove2me | Theorems.hex_77.hex_de.Thm_PI_UnitaryGroupMassFormula_FdegHpk_scale_eq
-- name    : PI.UnitaryGroupMassFormula.FdegHpk.scale_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:56:00.000325+00:00
-- url     : https://prove2.me/theorems/77dee223-bec3-59a7-81b3-bc8d8cd39527
-- title:
--   Fdeg Hpk: scale eq
-- statement:
--   The Fdeg Hpk construction uses the scale eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L92-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L92-L109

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

theorem PI.UnitaryGroupMassFormula.FdegHpk.scale_eq (ε : Fin n → Bool) {P P₂ : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (hP₂ : IsUnit P₂)
    (hJ : P₂ᴴ * Jm ε * P₂ = Pᴴ * Jm ε * P) (c c₂ : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : (c • muG ε).map (PI.UnitaryGroupMassFormula.BesselL2FixAtZero.conjPrime₂ ε P) = (c₂ • muG ε).map (PI.UnitaryGroupMassFormula.BesselL2FixAtZero.conjPrime₂ ε P₂)) :
    c = c₂ := by sorry
