-- Prove2me | Theorems.hex_9d.hex_b8.Thm_Formalism_L2_Th1_G_curve_jets_unramified_holds
-- name    : Formalism.L2.Th1.G.curve_jets_unramified_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:17:49.716261+00:00
-- url     : https://prove2.me/theorems/9db89fba-855c-4ba2-898b-ed31a2d1a766
-- title:
--   G: curve jets unramified holds
-- statement:
--   The G construction uses the curve jets unramified holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveJetsUnramifiedHolds.lean#L105-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/RamifiedCurveKernels/PairedSquareJets/CurveJetsUnramifiedHolds.lean#L105-L107

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
open InflationOneCocycles

theorem Formalism.L2.Th1.G.curve_jets_unramified_holds : CurveJetsUnram := by sorry
