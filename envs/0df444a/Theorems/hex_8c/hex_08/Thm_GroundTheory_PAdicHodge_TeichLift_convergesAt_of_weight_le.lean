-- Prove2me | Theorems.hex_8c.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_weight_le
-- name    : GroundTheory.PAdicHodge.TeichLift.convergesAt_of_weight_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:51:06.709859+00:00
-- url     : https://prove2.me/theorems/8c08baae-abe4-5256-987a-5e3f945b10e9
-- title:
--   Teich Lift: converges At of weight le
-- statement:
--   The Teich Lift construction uses the converges At of weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L191-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ExtRobbaUnits.lean#L191-L208

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}

theorem GroundTheory.PAdicHodge.TeichLift.convergesAt_of_weight_le {X : Γ} {ρ ρ' C' : ℝ} (hρ : 0 < ρ) (hρρ' : ρ < ρ')
    (h : ∀ m : ℕ, ‖T.coeff X m‖ * ρ' ^ (m : ℤ) ≤ C') : ConvergesAt (T.zcoeff X) ρ := by sorry
