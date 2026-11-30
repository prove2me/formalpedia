-- Prove2me | Theorems.hex_65.hex_75.Thm_LateralTheory_DivDb_ScalarFixedPointsUnderAeval_FixScal_of
-- name    : LateralTheory.DivDb.ScalarFixedPointsUnderAeval.FixScal_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:52:34.716751+00:00
-- url     : https://prove2.me/theorems/657530d1-2f13-5495-9df7-f7c0d130c059
-- title:
--   Scalar Fixed Points Under Aeval: Fix Scal of
-- statement:
--   The Scalar Fixed Points Under Aeval construction uses the Fix Scal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean#L55-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FixScalOf.lean#L55-L102

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalEig
import Definitions.hex_7f.hex_7e.Def_Development_EtaleCohomology_DivisorCycles_FixScalOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ScalarFixedPointsUnderAeval
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.ScalarFixedPointsUnderAeval.FixScal_of : LateralTheory.DivDb.CycleCountPf.FixScal := by sorry
