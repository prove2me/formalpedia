-- Prove2me | Theorems.hex_b5.hex_77.Thm_GlobalTheory_T_lift_restriction_bijective_low_degrees
-- name    : GlobalTheory.T.lift_restriction_bijective_low_degrees
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:53:41.877156+00:00
-- url     : https://prove2.me/theorems/b5770598-21de-5559-815f-419b3ff91d08
-- title:
--   T: lift restriction bijective low degrees
-- statement:
--   The T construction uses the lift restriction bijective low degrees property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftRestrictionBijectiveLowDegreesStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftRestrictionBijectiveLowDegreesStatement.lean#L7-L8

import Mathlib
import Definitions.hex_61.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRestrictionBijectiveLowDegrees
import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_33.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftRestrictionBijectiveLowDegreesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lift_restriction_bijective_low_degrees : ∀ (D : Data) (Λ : Lift D), ((KK D.κ D.t).resMap Λ.L).PullbackBijectiveDegreesOneTwo := by sorry
