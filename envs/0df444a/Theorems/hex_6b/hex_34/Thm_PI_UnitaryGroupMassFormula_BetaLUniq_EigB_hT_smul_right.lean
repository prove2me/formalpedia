-- Prove2me | Theorems.hex_6b.hex_34.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_EigB_hT_smul_right
-- name    : PI.UnitaryGroupMassFormula.BetaLUniq.EigB.hT_smul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:56:33.14159+00:00
-- url     : https://prove2.me/theorems/6b344ab9-c25b-49f1-a9ec-1c61faccb592
-- title:
--   Eig B: h T smul right
-- statement:
--   The Eig B construction uses the h T smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/FlagVectorMemLocalization.lean#L96-L97

import Mathlib
import Definitions.hex_49.hex_58.Def_Formalism_PeriodIntegrals_BetaLUniq
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_18.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_EqZeroOfNormLtOne
import Definitions.hex_6f.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_FlagVectorMemLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat IsDedekindDomain
open PI.UnitaryGroupMassFormula.BetaLUniq.EigA
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq PI.UnitaryGroupMassFormula.BetaLUniq.EigB
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E}

theorem PI.UnitaryGroupMassFormula.BetaLUniq.EigB.hT_smul_right (c : E) (x y : S.V) : S.hT x (c • y) = c * S.hT x y := by sorry
