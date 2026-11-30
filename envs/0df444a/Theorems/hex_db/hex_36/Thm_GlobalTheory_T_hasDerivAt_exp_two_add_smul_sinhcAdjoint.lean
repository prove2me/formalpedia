-- Prove2me | Theorems.hex_db.hex_36.Thm_GlobalTheory_T_hasDerivAt_exp_two_add_smul_sinhcAdjoint
-- name    : GlobalTheory.T.hasDerivAt_exp_two_add_smul_sinhcAdjoint
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:37:10.126445+00:00
-- url     : https://prove2.me/theorems/db369703-5d72-5b92-873a-9e75049ae5f3
-- title:
--   T: has Deriv At exp two add smul sinhc Adjoint
-- statement:
--   The T construction uses the has Deriv At exp two add smul sinhc Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtExpTwoAddSmulSinhcAdjointStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtExpTwoAddSmulSinhcAdjointStatement.lean#L8-L9

import Mathlib
import Definitions.hex_c1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjoint
import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_26.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hasDerivAt_exp_two_add_smul_sinhcAdjoint : ∀ (p q : ℕ) (Y V : Mat p q) (a b : Ix p q), HasDerivAt (fun t : ℝ => NormedSpace.exp (Y + Y + t • V) a b) ((NormedSpace.exp Y * sAd Y V * NormedSpace.exp Y) a b) 0 := by sorry
