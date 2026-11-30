-- Prove2me | Theorems.hex_79.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_teich_add_sub_of_le
-- name    : GroundTheory.PAdicHodge.TeichLift.prefixLe_teich_add_sub_of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T23:45:53.672093+00:00
-- url     : https://prove2.me/theorems/791df2dd-113b-479a-ba97-c5cb358c3d0f
-- title:
--   Teich Lift: prefix Le teich add sub of le
-- statement:
--   The Teich Lift construction uses the prefix Le teich add sub of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTeich.lean#L637-L654
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaTeich.lean#L637-L654

import Mathlib
import Definitions.hex_c2.hex_46.Def_GroundTheory_PAdicHodge_ExtRobbaTeich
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
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open Ideal
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CharP L p]
  [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)

theorem GroundTheory.PAdicHodge.TeichLift.prefixLe_teich_add_sub_of_le {a e : L} {B δ : ℝ} (ha : ‖a‖ ≤ B) (he : ‖e‖ ≤ δ) (hδ : 0 ≤ δ)
    (hδB : δ ≤ B) (k : ℕ) :
    T.PrefixLe (T.teich (a + e) - T.teich a - T.teich e) k
      (B ^ (1 - ((p ^ k : ℕ) : ℝ)⁻¹) * δ ^ ((p ^ k : ℕ) : ℝ)⁻¹) := by sorry
