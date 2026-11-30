-- Prove2me | Theorems.hex_b6.hex_dd.Thm_GlobalTheory_T_traceRowOperatorPower_dualWeyl_field_smul
-- name    : GlobalTheory.T.traceRowOperatorPower_dualWeyl_field_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:26:46.039849+00:00
-- url     : https://prove2.me/theorems/b6ddb8e3-a383-5b94-8b61-fcf161984dc3
-- title:
--   T: trace Row Operator Power dual Weyl field smul
-- statement:
--   The T construction uses the trace Row Operator Power dual Weyl field smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceRowOperatorPowerDualWeylFieldSmulStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceRowOperatorPowerDualWeylFieldSmulStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylFieldSmul
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_2c.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceRowOperatorPowerDualWeylFieldSmulStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.traceRowOperatorPower_dualWeyl_field_smul : ∀ (k : Type) [Field k] (N : ℕ) (ν : Fin N → ℕ), Antitone ν → ∀ j : ℕ, ∀ f ∈ dualWeyl k N N ν, gel k N N j f = hcVal k (fun i => (ν i : k)) j • f := by sorry
