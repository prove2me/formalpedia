-- Prove2me | Theorems.hex_d4.hex_53.Thm_GlobalTheory_Published_siegelEisensteinContinuation_of_doublingMethod
-- name    : GlobalTheory.Published.siegelEisensteinContinuation_of_doublingMethod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:37:03.496765+00:00
-- url     : https://prove2.me/theorems/d453b754-946d-5b95-87b3-f8b51771657b
-- title:
--   Published: siegel Eisenstein Continuation of doubling Method
-- statement:
--   The Published construction uses the siegel Eisenstein Continuation of doubling Method property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelEisensteinContinuationOfDoublingMethod.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SiegelWeil₂/SiegelEisensteinContinuationOfDoublingMethod.lean#L21-L22

import Mathlib
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Eis

theorem GlobalTheory.Published.siegelEisensteinContinuation_of_doublingMethod (h : DoublingMethod) : SiegelEisensteinContinuation := by sorry
