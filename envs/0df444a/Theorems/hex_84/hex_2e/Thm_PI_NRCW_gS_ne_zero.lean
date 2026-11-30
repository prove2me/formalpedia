-- Prove2me | Theorems.hex_84.hex_2e.Thm_PI_NRCW_gS_ne_zero
-- name    : PI.NRCW.gS_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:57.32982+00:00
-- url     : https://prove2.me/theorems/842e364b-c511-56a4-89f7-eea74ecf9b2e
-- title:
--   NRCW: g S ne zero
-- statement:
--   The NRCW construction uses the g S ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/TraceIntOfMulDd.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationChange/TraceIntOfMulDd.lean#L16-L18

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_4d.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_TraceIntOfMulDd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.NRCW.gS_ne_zero (D : D7) : gS D ≠ 0 := by sorry
