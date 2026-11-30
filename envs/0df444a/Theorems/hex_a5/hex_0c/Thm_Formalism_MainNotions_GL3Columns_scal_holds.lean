-- Prove2me | Theorems.hex_a5.hex_0c.Thm_Formalism_MainNotions_GL3Columns_scal_holds
-- name    : Formalism.MainNotions.GL3Columns.scal_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:57:51.046866+00:00
-- url     : https://prove2.me/theorems/a50c20bf-d7b5-562f-b9f8-a0b2e691a5b8
-- title:
--   GL3 Columns: scal holds
-- statement:
--   The GL3 Columns construction uses the scal holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ThetaIsometryFactsHold.lean#L26-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/ThetaIsometryFactsHold.lean#L26-L26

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

theorem Formalism.MainNotions.GL3Columns.scal_holds (D : D7) : scal D := by sorry
