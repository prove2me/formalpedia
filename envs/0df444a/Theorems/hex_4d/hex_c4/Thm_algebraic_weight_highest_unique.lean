-- Prove2me | Theorems.hex_4d.hex_c4.Thm_algebraic_weight_highest_unique
-- name    : algebraic_weight_highest_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:22:35.620737+00:00
-- url     : https://prove2.me/theorems/4dc46002-8b64-5833-ba60-9ed3f899f7b4
-- title:
--   algebraic weight highest unique: algebraic weight highest unique
-- statement:
--   The algebraic weight highest unique construction uses the algebraic weight highest unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AlgWtHwUnq.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/AlgWtHwUnq.lean#L6-L8

import Definitions.hex_2b.hex_e4.Def_Formalism_PeriodIntegrals_AlgWtHwUnq
import Definitions.hex_c6.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_DensityFirstBound
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction
import Definitions.hex_cc.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStepSubstitution
import Definitions.hex_47.hex_41.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AlgWtHwUnq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem algebraic_weight_highest_unique (L : Type) [Field L] [NumberField L] [NumberField.IsCMField L] (n : ℕ) : PI.AlgWtHwUnq.Stmt L n := by sorry
