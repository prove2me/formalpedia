-- Prove2me | Theorems.hex_87.hex_8f.Thm_Formalism_L2_S_Pv_HaarSubS_measH_of
-- name    : Formalism.L2.S.Pv.HaarSubS.measH_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:27:55.950305+00:00
-- url     : https://prove2.me/theorems/878f55dc-9b54-5be3-9fb3-d2e3299c49ca
-- title:
--   Haar Sub S: meas H of
-- statement:
--   The Haar Sub S construction uses the meas H of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSH.lean#L120-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSH.lean#L120-L151

import Mathlib
import Definitions.hex_01.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubS
import Definitions.hex_a2.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Measure NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.S.Pv.HaarSubS.measH_of (hD : SDecomp) : MeasH := by sorry
