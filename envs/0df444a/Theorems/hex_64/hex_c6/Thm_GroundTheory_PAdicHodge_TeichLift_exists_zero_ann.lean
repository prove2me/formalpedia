-- Prove2me | Theorems.hex_64.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_exists_zero_ann
-- name    : GroundTheory.PAdicHodge.TeichLift.exists_zero_ann
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:28.952221+00:00
-- url     : https://prove2.me/theorems/64c6b097-3e99-511b-a886-0942ce81df87
-- title:
--   Teich Lift: exists zero ann
-- statement:
--   The Teich Lift construction uses the exists zero ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L253-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L253-L424

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
set_option maxHeartbeats 1600000

theorem GroundTheory.PAdicHodge.TeichLift.exists_zero_ann (v : T.Ann ρ0 σ0) (hv : ∀ s, 0 < T.annNorm ρ0 σ0 s v) (r : AnnRad ρ0 σ0)
    (hr0 : (σ0 : ℝ) < r) (hr1 : (r : ℝ) < ρ0) (c0 : T.Econ ρ0)
    (hc0 : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c0) < T.annNorm ρ0 σ0 s v)
    (hm : 1 ≤ T.mult (c0 : T.RobbaExt ρ0) r) :
    ∃ (ξ : T.int) (hξ : T.IsPrimOne ξ) (hrad : T.ptRad ξ = r),
      T.annEval hξ (by rw [hrad]; exact r.2) v = 0 := by sorry
