-- Prove2me | Theorems.hex_90.hex_64.Thm_PI_UnitaryGroupMassFormula_UnitDetRoot_theta_sq
-- name    : PI.UnitaryGroupMassFormula.UnitDetRoot.theta_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T21:43:50.626328+00:00
-- url     : https://prove2.me/theorems/90640fc1-1572-4e58-8a8a-1e6acfe837fa
-- title:
--   Unit Det Root: theta sq
-- statement:
--   The Unit Det Root construction uses the theta sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitDeterminantRoot/NormLeOneOfRoot.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/UnitDeterminantRoot/NormLeOneOfRoot.lean#L61-L68

import Definitions.hex_20.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_GlobalLUnit
import Definitions.hex_74.hex_ac.Def_Lemmata_GeneralBFactLeftTer_Imports
import Definitions.hex_b7.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitDeterminantRoot_NormLeOneOfRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UnitDetRoot
open PI

theorem PI.UnitaryGroupMassFormula.UnitDetRoot.theta_sq {a : ℕ} {b c : ℤ} {d : ℕ} (hok : UnitDetRootDefs.CmOK a b c d) :
    UnitDetRootDefs.cmTheta b d ^ 2 = b * UnitDetRootDefs.cmTheta b d - (a : ℂ) * c := by sorry
