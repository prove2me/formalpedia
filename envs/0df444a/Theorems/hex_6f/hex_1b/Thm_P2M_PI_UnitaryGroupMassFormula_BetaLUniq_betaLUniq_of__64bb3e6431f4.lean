-- Prove2me | Theorems.hex_6f.hex_1b.Thm_P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of__64bb3e6431f4
-- name    : P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of__64bb3e6431f4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:39:44.597347+00:00
-- url     : https://prove2.me/theorems/6f1b4f63-d634-404c-90e3-86e7624e9639
-- title:
--   P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of  64bb3e6431f4: P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of  64bb3e6431f4
-- statement:
--   The P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of  64bb3e6431f4 construction uses the P2 M PI Unitary Group Mass Formula Beta LUniq beta LUniq of  64bb3e6431f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L299-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BetaUniqueness/LineReduce.lean#L299-L307

import Mathlib
import Definitions.hex_33.hex_a8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Skeleton
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_ad.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_LineReduce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaLUniq
open PI.BetaLUniq
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of__64bb3e6431f4 (h1 : GramNondeg) (h2 : AgreeOnH) (h3 : WAniso) (h4 : LineReduce')
    (h5 : EigenvalueLastLineOne) : PI.BetaLUniq := by sorry

alias «PI».«UnitaryGroupMassFormula».«BetaLUniq».«betaLUniq_of'» := P2M_PI_UnitaryGroupMassFormula_BetaLUniq_betaLUniq_of__64bb3e6431f4
