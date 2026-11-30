-- Prove2me | Theorems.hex_b5.hex_8c.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_normMM_of_JD
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_JD
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:54:28.849221+00:00
-- url     : https://prove2.me/theorems/b58c2c97-11e7-5a1a-8789-1f613094f41a
-- title:
--   R6: norm MM of JD
-- statement:
--   The R6 construction uses the norm MM of JD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/NormMMOfJD.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/NormMMOfJD.lean#L9-L10

import Mathlib
import Definitions.hex_1e.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ProdAbsNormDifferentIdealPowers
import Definitions.hex_9a.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NMPseudoOf
import Definitions.hex_92.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountCoeEqMultiplicity
import Definitions.hex_dd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DeterminantLocal
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_JD (hE : JordanExists) (hD : DetLocal) : Formalism.L2.SG.Pf.Cnt.NormMM := by sorry
