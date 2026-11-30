-- Prove2me | Theorems.hex_5e.hex_03.Thm_GroundTheory_PAdicHodge_DMTeich_frob_iterate_algebraMap
-- name    : GroundTheory.PAdicHodge.DMTeich.frob_iterate_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:28:55.283996+00:00
-- url     : https://prove2.me/theorems/5e03a49b-65a3-542b-8474-f4883cb3e822
-- title:
--   DMTeich: frob iterate algebra Map
-- statement:
--   The DMTeich construction uses the frob iterate algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L614-L621
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L614-L621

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

theorem GroundTheory.PAdicHodge.DMTeich.frob_iterate_algebraMap (e : ℕ) (w : Γ) :
    (⇑F.toB)^[e] (algebraMap Γ T.B w) = algebraMap Γ T.B (((F.φ : Γ →+* Γ) ^ e) w) := by sorry
