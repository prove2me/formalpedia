-- Prove2me | Theorems.hex_9a.hex_8f.Thm_GroundTheory_PAdicHodge_TeichLift_one_mem_span_of_coprime
-- name    : GroundTheory.PAdicHodge.TeichLift.one_mem_span_of_coprime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:47:28.036676+00:00
-- url     : https://prove2.me/theorems/9a8ff0e2-1635-58d9-b3b1-a873b1726eb3
-- title:
--   Teich Lift: one mem span of coprime
-- statement:
--   The Teich Lift construction uses the one mem span of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L171-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BoundOfEventuallyAntitone.lean#L171-L271

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE

theorem GroundTheory.PAdicHodge.TeichLift.one_mem_span_of_coprime {x y : T.RobbaExt ρ0} (hx : x ≠ 0)
    (hcop : ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
      ¬ (T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) x = 0 ∧
        T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) y = 0)) :
    (1 : T.RobbaTilde) ∈ Ideal.span {T.ofRad ρ0 x, T.ofRad ρ0 y} := by sorry
