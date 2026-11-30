-- Prove2me | Theorems.hex_80.hex_73.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_sum
-- name    : GroundTheory.PAdicHodge.DMTeich.IsInt.sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:48:18.58251+00:00
-- url     : https://prove2.me/theorems/807367a3-84ad-5f20-a130-ec2bc618f651
-- title:
--   Is Int: sum
-- statement:
--   The Is Int construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L236-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/DMTeichBasic.lean#L236-L243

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

theorem GroundTheory.PAdicHodge.DMTeich.IsInt.sum {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → T.B)
    (h : ∀ i ∈ s, IsInt U n (f i)) : IsInt U n (∑ i ∈ s, f i) := by sorry
