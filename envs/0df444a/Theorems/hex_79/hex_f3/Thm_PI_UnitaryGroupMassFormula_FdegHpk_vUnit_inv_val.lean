-- Prove2me | Theorems.hex_79.hex_f3.Thm_PI_UnitaryGroupMassFormula_FdegHpk_vUnit_inv_val
-- name    : PI.UnitaryGroupMassFormula.FdegHpk.vUnit_inv_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:37.734406+00:00
-- url     : https://prove2.me/theorems/79f3103a-a070-5a3c-b45b-64cdde2d5f18
-- title:
--   Fdeg Hpk: v Unit inv val
-- statement:
--   The Fdeg Hpk construction uses the v Unit inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L54-L56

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

theorem PI.UnitaryGroupMassFormula.FdegHpk.vUnit_inv_val {P P₂ : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (hP₂ : IsUnit P₂) :
    (((vUnit hP hP₂)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = P₂ * P⁻¹ := by sorry
