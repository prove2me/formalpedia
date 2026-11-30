-- Prove2me | Theorems.hex_50.hex_c4.Thm_PI_FHS_harmSplit
-- name    : PI.FHS.harmSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T10:08:15.792856+00:00
-- url     : https://prove2.me/theorems/50c433cc-508b-5014-86fc-0a446ba9efe7
-- title:
--   FHS: harm Split
-- statement:
--   The FHS construction uses the harm Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockHarmonicSplitting/MinusPartOfMem.lean#L55-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockHarmonicSplitting/MinusPartOfMem.lean#L55-L79

import Definitions.hex_6d.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_FockCore
import Definitions.hex_99.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_ConjTransposeOneKronecker
import Definitions.hex_ce.hex_0d.Def_Formalism_PeriodIntegrals_FockDegreeTwoParts
import Definitions.hex_2c.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_MinusPartOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix FockH1Action
open PI PI.FHS
variable {p q r s : ℕ}

theorem PI.FHS.harmSplit : PI.FockDegreeTwoParts.HarmSplit := by sorry
