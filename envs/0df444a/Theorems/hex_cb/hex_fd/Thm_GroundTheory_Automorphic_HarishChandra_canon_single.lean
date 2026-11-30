-- Prove2me | Theorems.hex_cb.hex_fd.Thm_GroundTheory_Automorphic_HarishChandra_canon_single
-- name    : GroundTheory.Automorphic.HarishChandra.canon_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:05:14.2358+00:00
-- url     : https://prove2.me/theorems/cbfda123-c91b-420b-9ca6-350eae51c099
-- title:
--   Harish Chandra: canon single
-- statement:
--   The Harish Chandra construction uses the canon single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/VermaCoordEqZeroOfMemNPlusU.lean#L155-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/VermaCoordEqZeroOfMemNPlusU.lean#L155-L168

import Mathlib
import Definitions.hex_0f.hex_cd.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_Projection
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
open MvPolynomial
variable {n : ℕ}

theorem GroundTheory.Automorphic.HarishChandra.canon_single (a : Fin n × Fin n) (m : ℕ) : canon (Finsupp.single a m) = e a ^ m := by sorry
