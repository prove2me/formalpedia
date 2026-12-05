-- Prove2me | Theorems.hex_5d.hex_cb.Thm_GlobalTheory_T_twistedPeriodDecomposition_of_classwiseTwistedPairingIntegral
-- name    : GlobalTheory.T.twistedPeriodDecomposition_of_classwiseTwistedPairingIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:53:49.16357+00:00
-- url     : https://prove2.me/theorems/5dcb1bd5-7080-5308-8958-9a578f3bb7d0
-- title:
--   T: twisted Period Decomposition of classwise Twisted Pairing Integral
-- statement:
--   The T construction uses the twisted Period Decomposition of classwise Twisted Pairing Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPeriodDecompositionOfClasswiseTwistedPairStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TwistedPeriodDecompositionOfClasswiseTwistedPairStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d9.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodDecompositionOfClasswiseTwistedPair
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_09.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedPeriodDecompositionOfClasswiseTwistedPairStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Forms
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedPeriodDecomposition_of_classwiseTwistedPairingIntegral : ∀ (D : D7) (cf : Formalism.L2.Host.CharFrame D) (nch : NChoice D) (tp : Formalism.L2.Host.TupTied D cf nch) (C : ColsTiedSym D) (Tw : TwForms D) (t : SymmetricTwistedColumnsAtPrimes tp C Tw) (Y : DivX D) (u : D.what₂.Word) (μ : D.what₂.Tup) (hμ : μ ≠ D.what₂.mu0), GlobalTheory.PerQ.PerDecTwT Y t u μ hμ → Formalism.MainNotions.RT.PeriodPointConditions.PerDecTw D Y Tw u μ := by sorry
