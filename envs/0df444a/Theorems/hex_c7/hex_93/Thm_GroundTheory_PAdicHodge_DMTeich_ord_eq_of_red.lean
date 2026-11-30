-- Prove2me | Theorems.hex_c7.hex_93.Thm_GroundTheory_PAdicHodge_DMTeich_ord_eq_of_red
-- name    : GroundTheory.PAdicHodge.DMTeich.ord_eq_of_red
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:51:12.730491+00:00
-- url     : https://prove2.me/theorems/c7938125-aab2-4bdd-9031-db252cb81d9e
-- title:
--   DMTeich: ord eq of red
-- statement:
--   The DMTeich construction uses the ord eq of red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L316-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L316-L319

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

theorem GroundTheory.PAdicHodge.DMTeich.ord_eq_of_red {a : T.B} {n : ℤ} {w : Γ} (hw : T.red w ≠ 0)
    (h : a = U.ϖ ^ n * algebraMap Γ T.B w) : ord U a = n := by sorry
