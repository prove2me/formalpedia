-- Prove2me | Theorems.hex_89.hex_10.Thm_GroundTheory_Automorphic_CuspidalSpectrum_mem_unipBall_of_val_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.mem_unipBall_of_val_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:05:56.161413+00:00
-- url     : https://prove2.me/theorems/89104261-d68f-5d1a-9da4-57c53ae2e50e
-- title:
--   Cuspidal Spectrum: mem unip Ball of val eq
-- statement:
--   The Cuspidal Spectrum construction uses the mem unip Ball of val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L141-L148

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure] {β : ArchMatrix K n → ℝ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.mem_unipBall_of_val_eq {k : ℕ} {Y : Fin k → ArchMatrix K n} (hY : ∀ i j, Y i * Y j = 0)
    {R : ℝ} (hR : ∀ i, ‖Y i‖ ≤ R) {C : ArchUnits K n} {ε : Fin k → Bool}
    (hC : (C : ArchMatrix K n) = 1 + altPoint Y ε) : C ∈ unipBall (k * R) := by sorry
