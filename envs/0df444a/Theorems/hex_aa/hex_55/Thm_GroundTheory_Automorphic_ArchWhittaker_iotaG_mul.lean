-- Prove2me | Theorems.hex_aa.hex_55.Thm_GroundTheory_Automorphic_ArchWhittaker_iotaG_mul
-- name    : GroundTheory.Automorphic.ArchWhittaker.iotaG_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:29:00.041807+00:00
-- url     : https://prove2.me/theorems/aa554c19-594c-48fa-964b-4edb460602cb
-- title:
--   Arch Whittaker: iota G mul
-- statement:
--   The Arch Whittaker construction uses the iota G mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L385-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L385-L392

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

theorem GroundTheory.Automorphic.ArchWhittaker.iotaG_mul (g g' : FiltrationCocycleLiftCriterion) : iotaG (g * g') = iotaG g' * iotaG g := by sorry
