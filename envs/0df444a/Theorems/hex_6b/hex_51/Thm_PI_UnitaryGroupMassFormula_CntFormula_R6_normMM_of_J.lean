-- Prove2me | Theorems.hex_6b.hex_51.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_normMM_of_J
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_J
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:34.062443+00:00
-- url     : https://prove2.me/theorems/6b512c45-6f97-4dc3-a197-af664c366a76
-- title:
--   R6: norm MM of J
-- statement:
--   The R6 construction uses the norm MM of J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/NormMMOfJD.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/NormMMOfJD.lean#L12-L13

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

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.normMM_of_J (hE : JordanExists) : Formalism.L2.SG.Pf.Cnt.NormMM := by sorry
