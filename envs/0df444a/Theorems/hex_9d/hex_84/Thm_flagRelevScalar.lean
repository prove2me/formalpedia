-- Prove2me | Theorems.hex_9d.hex_84.Thm_flagRelevScalar
-- name    : flagRelevScalar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:42:28.907356+00:00
-- url     : https://prove2.me/theorems/9d84e273-eb49-5ef2-bfee-dc80313dc8a2
-- title:
--   flag Relev Scalar: flag Relev Scalar
-- statement:
--   The flag Relev Scalar construction uses the flag Relev Scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FlagRelevScalar.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/FlagRelevScalar.lean#L6-L8

import Mathlib
import Definitions.hex_4a.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExistsAlt
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Definitions.hex_f0.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_Assemble
import Definitions.hex_09.hex_64.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FlagRelevScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem flagRelevScalar (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] [Algebra K E] : Formalism.L2.SG.IdCell.RelevScalar E K := by sorry
