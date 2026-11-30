-- Prove2me | Theorems.hex_7c.hex_6e.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_two_pi
-- name    : GroundTheory.Automorphic.ArchWhittaker.kMat_two_pi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:14.930797+00:00
-- url     : https://prove2.me/theorems/7c6e9dfa-d618-4991-b714-22cb71e57449
-- title:
--   Arch Whittaker: k Mat two pi
-- statement:
--   The Arch Whittaker construction uses the k Mat two pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/FiltrationCocycleLiftCriterion.lean#L72-L74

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

theorem GroundTheory.Automorphic.ArchWhittaker.kMat_two_pi : kMat (2 * Real.pi) = 1 := by sorry
