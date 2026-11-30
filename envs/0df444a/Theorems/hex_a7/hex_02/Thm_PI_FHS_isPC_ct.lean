-- Prove2me | Theorems.hex_a7.hex_02.Thm_PI_FHS_isPC_ct
-- name    : PI.FHS.isPC_ct
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:29:43.123946+00:00
-- url     : https://prove2.me/theorems/a7028a25-2822-4bc6-a5b5-904fb712059d
-- title:
--   FHS: is PC ct
-- statement:
--   The FHS construction uses the is PC ct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockHarmonicSplitting/ConjTransposeOneKronecker.lean#L92-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockHarmonicSplitting/ConjTransposeOneKronecker.lean#L92-L94

import Definitions.hex_65.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_FockInnerSelfReNonneg
import Definitions.hex_99.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockHarmonicSplitting_ConjTransposeOneKronecker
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

theorem PI.FHS.isPC_ct {Z : Mat p q} (h : IsPC Z) : IsPC Zᴴ := by sorry
