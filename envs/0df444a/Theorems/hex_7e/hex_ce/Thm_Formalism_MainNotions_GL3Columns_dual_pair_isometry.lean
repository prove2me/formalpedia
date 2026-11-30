-- Prove2me | Theorems.hex_7e.hex_ce.Thm_Formalism_MainNotions_GL3Columns_dual_pair_isometry
-- name    : Formalism.MainNotions.GL3Columns.dual_pair_isometry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:01:19.568727+00:00
-- url     : https://prove2.me/theorems/7eceb678-bdf9-5b2a-a7f0-4560751b545d
-- title:
--   GL3 Columns: dual pair isometry
-- statement:
--   The GL3 Columns construction uses the dual pair isometry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ThetaIsometryFactsHold.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ThetaIsometryFactsHold.lean#L18-L18

import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_da.hex_a4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoDualPair
import Definitions.hex_e3.hex_88.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoFunV
import Definitions.hex_4f.hex_91.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoScaleA
import Definitions.hex_b7.hex_47.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoInvMetric
import Definitions.hex_e1.hex_86.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ScalDeg
import Definitions.hex_ea.hex_db.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IsoDerivB
import Definitions.hex_01.hex_79.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwCauchyBinet
import Definitions.hex_9f.hex_1a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwMinorExpand
import Definitions.hex_72.hex_c6.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwMain
import Definitions.hex_e1.hex_fa.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwEval
import Definitions.hex_c4.hex_d8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WwInjective
import Definitions.hex_02.hex_4c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_ThetaIsometryFactsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric

theorem Formalism.MainNotions.GL3Columns.dual_pair_isometry (D : D7) : IsometryOntoDualFrames D := by sorry
