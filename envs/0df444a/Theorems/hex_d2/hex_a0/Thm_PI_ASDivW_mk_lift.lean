-- Prove2me | Theorems.hex_d2.hex_a0.Thm_PI_ASDivW_mk_lift
-- name    : PI.ASDivW.mk_lift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:53.161796+00:00
-- url     : https://prove2.me/theorems/d2a0d2f6-a1f1-4506-8c55-54bf6816ab92
-- title:
--   ASDiv W: mk lift
-- statement:
--   The ASDiv W construction uses the mk lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TiltedDivisibility/TiltDivOfGeneral.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TiltedDivisibility/TiltDivOfGeneral.lean#L18-L20

import Mathlib
import Definitions.hex_aa.hex_a1.Def_Formalism_PeriodIntegrals_ArtSch
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_df.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TiltedDivisibility_TiltDivOfGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.ASDivW
open scoped NNReal
open Ideal
variable {K : Type*} [Field K] {v : Valuation K ℝ≥0} {O : Type*} [CommRing O] [Algebra O K]
  {p : ℕ} [Fact p.Prime] [Fact (¬ IsUnit (p : O))] [IsAdicComplete (span {(p : O)}) O]

theorem PI.ASDivW.mk_lift (u : PreTilt O p) (m : ℕ) :
    Ideal.Quotient.mk (span {(p : O)}) (lift u m) = PreTilt.coeff m u := by sorry
