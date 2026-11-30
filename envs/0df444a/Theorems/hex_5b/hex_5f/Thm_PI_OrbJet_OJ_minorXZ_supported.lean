-- Prove2me | Theorems.hex_5b.hex_5f.Thm_PI_OrbJet_OJ_minorXZ_supported
-- name    : PI.OrbJet.OJ.minorXZ_supported
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:39.138453+00:00
-- url     : https://prove2.me/theorems/5b5f1415-a501-58f0-a38c-46ce2ddcb3ad
-- title:
--   OJ: minor XZ supported
-- statement:
--   The OJ construction uses the minor XZ supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitPowerSeriesCoefficients/JetRen.lean#L36-L46

import Definitions.hex_f7.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetMul
import Definitions.hex_05.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitPowerSeriesCoefficients_JetRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open PI PI.OrbJet PI.OrbJet.OJ
variable {Lt Lt' : Type} {N0 N1 : ℕ}

theorem PI.OrbJet.OJ.minorXZ_supported (s : Lt) (p : ℕ) (I : Fin p ↪o Fin N1) :
    minorXZ N0 N1 s p I ∈ MvPolynomial.supported ℤ (xzLetter (Lt := Lt) (N0 := N0) (N1 := N1) ⁻¹' {s}) := by sorry
