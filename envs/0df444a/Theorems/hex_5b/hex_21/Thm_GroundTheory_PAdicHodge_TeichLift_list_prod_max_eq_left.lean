-- Prove2me | Theorems.hex_5b.hex_21.Thm_GroundTheory_PAdicHodge_TeichLift_list_prod_max_eq_left
-- name    : GroundTheory.PAdicHodge.TeichLift.list_prod_max_eq_left
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:07:14.432153+00:00
-- url     : https://prove2.me/theorems/5b217691-9d1d-5cd7-ae41-649e29a1a39a
-- title:
--   Teich Lift: list prod max eq left
-- statement:
--   The Teich Lift construction uses the list prod max eq left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L486-L492
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/IsUnitAnnResOfMultEqZero.lean#L486-L492

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}

theorem GroundTheory.PAdicHodge.TeichLift.list_prod_max_eq_left (l : List T.Pt) {s : ℝ} (h : ∀ P ∈ l, s ≤ T.ptRad P.1) :
    (l.map fun P => max (T.ptRad P.1) s).prod = (l.map fun P => T.ptRad P.1).prod := by sorry
