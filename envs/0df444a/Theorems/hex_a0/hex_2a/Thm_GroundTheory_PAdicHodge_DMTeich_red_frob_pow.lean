-- Prove2me | Theorems.hex_a0.hex_2a.Thm_GroundTheory_PAdicHodge_DMTeich_red_frob_pow
-- name    : GroundTheory.PAdicHodge.DMTeich.red_frob_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:19:27.384805+00:00
-- url     : https://prove2.me/theorems/a02a50cf-3b9a-5c2d-a14c-cf8bb2a4016a
-- title:
--   DMTeich: red frob pow
-- statement:
--   The DMTeich construction uses the red frob pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L623-L629
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L623-L629

import Mathlib
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f9.hex_18.Def_GroundTheory_PAdicHodge_DMTeichBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.DMTeich
open TeichLift Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
variable {F : T.TeichFrob} (U : FixedUnif F)
open FixedUnif
variable {U}
variable {H : Type*} [AddCommGroup H] [Module T.B H]

theorem GroundTheory.PAdicHodge.DMTeich.red_frob_pow (e : ℕ) (w : Γ) :
    T.red (((F.φ : Γ →+* Γ) ^ e) w) = T.red w ^ p ^ (F.a * e) := by sorry
