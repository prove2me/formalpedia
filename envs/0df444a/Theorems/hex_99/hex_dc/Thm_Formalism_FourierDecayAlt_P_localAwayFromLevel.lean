-- Prove2me | Theorems.hex_99.hex_dc.Thm_Formalism_FourierDecayAlt_P_localAwayFromLevel
-- name    : Formalism.FourierDecayAlt.P.localAwayFromLevel
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:37:18.735266+00:00
-- url     : https://prove2.me/theorems/99dc863a-9816-4477-93de-bcc835fec603
-- title:
--   P: local Away From Level
-- statement:
--   The P construction uses the local Away From Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PeriodLatticeFactsSplitOfGeneral.lean#L74-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PeriodLatticeFactsSplitOfGeneral.lean#L74-L101

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.S6 Formalism.FourierDecayAlt.P.S6x1
open NumberField NumberField.IsCMField Module
open scoped nonZeroDivisors

theorem Formalism.FourierDecayAlt.P.localAwayFromLevel : Formalism.FourierDecayAlt.S6.LocOrdinary := by sorry
