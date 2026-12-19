-- Prove2me | Theorems.hex_56.hex_8e.Thm_GroundTheory_PAdicHodge_TeichLift_mult_eq_of_approx_ann
-- name    : GroundTheory.PAdicHodge.TeichLift.mult_eq_of_approx_ann
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:08:33.236383+00:00
-- url     : https://prove2.me/theorems/568e2734-eefd-5deb-a587-061e11769d8d
-- title:
--   Teich Lift: mult eq of approx ann
-- statement:
--   The Teich Lift construction uses the mult eq of approx ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L203-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PtEvalPtProdEqZeroOfMem.lean#L203-L225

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

theorem GroundTheory.PAdicHodge.TeichLift.mult_eq_of_approx_ann {v : T.Ann ρ0 σ0} {c c' : T.Econ ρ0}
    (hc : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c) < T.annNorm ρ0 σ0 s v)
    (hc' : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c') < T.annNorm ρ0 σ0 s v) {r : ℝ} (hr : (σ0 : ℝ) < r)
    (hrρ : r < ρ0) : T.mult (c : T.RobbaExt ρ0) r = T.mult (c' : T.RobbaExt ρ0) r := by sorry
