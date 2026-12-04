-- Prove2me | Theorems.hex_6f.hex_b4.Thm_UpperTheory_V_Af_CuspFin_hasUniv_of_step
-- name    : UpperTheory.V.Af.CuspFin.hasUniv_of_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:10:06.156611+00:00
-- url     : https://prove2.me/theorems/6fb48ab6-778d-5a4c-ad5a-c3202be7084e
-- title:
--   Cusp Fin: has Univ of step
-- statement:
--   The Cusp Fin construction uses the has Univ of step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/HasUnivOfStep.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/HasUnivOfStep.lean#L41-L44

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin

theorem UpperTheory.V.Af.CuspFin.hasUniv_of_step {n : ℕ} (step : ∀ ι : Type, HasUniv ι n → HasUniv (Option ι) n) (ι : Type) [Finite ι] :
    HasUniv ι n := by sorry
