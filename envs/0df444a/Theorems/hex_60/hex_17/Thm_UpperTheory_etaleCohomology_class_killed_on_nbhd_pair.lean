-- Prove2me | Theorems.hex_60.hex_17.Thm_UpperTheory_etaleCohomology_class_killed_on_nbhd_pair
-- name    : UpperTheory.etaleCohomology_class_killed_on_nbhd_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:03:59.746688+00:00
-- url     : https://prove2.me/theorems/601748f8-8ede-59ec-a841-54fc50aec0ff
-- title:
--   Upper Theory: etale Cohomology class killed on nbhd pair
-- statement:
--   The Upper Theory construction uses the etale Cohomology class killed on nbhd pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomologyClassKilledOnNbhdPair.lean#L31-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomologyClassKilledOnNbhdPair.lean#L31-L60

import Mathlib
import Definitions.hex_3a.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_NeighbourhoodKilling
import Definitions.hex_82.hex_b1.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomologyClassKilledOnNbhdPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
open UpperTheory.NaturalityElementwise

theorem UpperTheory.etaleCohomology_class_killed_on_nbhd_pair :
    LateralTheory.E.NeighbourhoodKilling.PairFive := by sorry
