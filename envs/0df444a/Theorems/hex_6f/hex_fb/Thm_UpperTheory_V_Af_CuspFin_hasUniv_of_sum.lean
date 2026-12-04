-- Prove2me | Theorems.hex_6f.hex_fb.Thm_UpperTheory_V_Af_CuspFin_hasUniv_of_sum
-- name    : UpperTheory.V.Af.CuspFin.hasUniv_of_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:09:30.806941+00:00
-- url     : https://prove2.me/theorems/6ffb4bf5-233f-52d9-ac13-269c30df4a84
-- title:
--   Cusp Fin: has Univ of sum
-- statement:
--   The Cusp Fin construction uses the has Univ of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/HasUnivOfStep.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/HasUnivOfStep.lean#L46-L48

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_3e.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_HasUnivOfStep
import Theorems.hex_5e.hex_97.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.CuspFin

theorem UpperTheory.V.Af.CuspFin.hasUniv_of_sum {n : ℕ} (one : HasUniv Unit n)
    (sum : ∀ ι κ : Type, HasUniv ι n → HasUniv κ n → HasUniv (ι ⊕ κ) n) (ι : Type) [Finite ι] : HasUniv ι n := by sorry
