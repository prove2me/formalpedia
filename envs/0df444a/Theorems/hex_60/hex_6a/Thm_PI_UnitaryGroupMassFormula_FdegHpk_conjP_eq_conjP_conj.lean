-- Prove2me | Theorems.hex_60.hex_6a.Thm_PI_UnitaryGroupMassFormula_FdegHpk_conjP_eq_conjP_conj
-- name    : PI.UnitaryGroupMassFormula.FdegHpk.conjP_eq_conjP_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:55:43.078199+00:00
-- url     : https://prove2.me/theorems/606aca8d-e698-59a5-acd9-830e4b7713b4
-- title:
--   Fdeg Hpk: conj P eq conj P conj
-- statement:
--   The Fdeg Hpk construction uses the conj P eq conj P conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HermitianFormalDegree/VUnitInvVal.lean#L75-L84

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

theorem PI.UnitaryGroupMassFormula.FdegHpk.conjP_eq_conjP_conj (ε : Fin n → Bool) {P P₂ : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P) (hP₂ : IsUnit P₂)
    (hJ : P₂ᴴ * Jm ε * P₂ = Pᴴ * Jm ε * P) (g : UJ ε) :
    PI.UnitaryGroupMassFormula.BesselL2FixAtZero.conjPrime₂ ε P₂ g = PI.UnitaryGroupMassFormula.BesselL2FixAtZero.conjPrime₂ ε P (vU ε hP hP₂ hJ * g * (vU ε hP hP₂ hJ)⁻¹) := by sorry
