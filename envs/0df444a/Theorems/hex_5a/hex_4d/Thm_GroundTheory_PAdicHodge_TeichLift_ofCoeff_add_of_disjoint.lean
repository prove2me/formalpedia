-- Prove2me | Theorems.hex_5a.hex_4d.Thm_GroundTheory_PAdicHodge_TeichLift_ofCoeff_add_of_disjoint
-- name    : GroundTheory.PAdicHodge.TeichLift.ofCoeff_add_of_disjoint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:18:56.921536+00:00
-- url     : https://prove2.me/theorems/5a4dda94-9122-5190-bc19-c6ca80de34d6
-- title:
--   Teich Lift: of Coeff add of disjoint
-- statement:
--   The Teich Lift construction uses the of Coeff add of disjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L18-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaDMSplit.lean#L18-L34

import Mathlib
import Definitions.hex_60.hex_9e.Def_GroundTheory_PAdicHodge_ExtRobbaDMLinear
import Definitions.hex_d4.hex_86.Def_GroundTheory_PAdicHodge_ExtRobbaDMSplit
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
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.ofCoeff_add_of_disjoint {f g : ℕ → L} (h : ∀ n, f n = 0 ∨ g n = 0) :
    T.ofCoeff f + T.ofCoeff g = T.ofCoeff (f + g) := by sorry
