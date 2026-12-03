-- Prove2me | Theorems.hex_6e.hex_c6.Thm_GroundTheory_Automorphic_HarishChandra_vermaCoord_e_pow
-- name    : GroundTheory.Automorphic.HarishChandra.vermaCoord_e_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T04:03:33.6432+00:00
-- url     : https://prove2.me/theorems/6ec6103a-e6a0-4dab-acdd-c20b732b5ec2
-- title:
--   Harish Chandra: verma Coord e pow
-- statement:
--   The Harish Chandra construction uses the verma Coord e pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/VermaCoordEqZeroOfMemNPlusU.lean#L170-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HarishChandraCentre/VermaCoordEqZeroOfMemNPlusU.lean#L170-L188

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

theorem GroundTheory.Automorphic.HarishChandra.vermaCoord_e_pow (lam : Fin n → ℂ) {a : Fin n × Fin n} (ha : IsLower a) (m : ℕ) :
    vermaCoord lam (e a ^ m) = Finsupp.single (Finsupp.single a m) 1 := by sorry
