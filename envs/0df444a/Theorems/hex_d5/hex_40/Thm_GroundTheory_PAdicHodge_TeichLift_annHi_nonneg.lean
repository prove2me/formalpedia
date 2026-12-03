-- Prove2me | Theorems.hex_d5.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_nonneg
-- name    : GroundTheory.PAdicHodge.TeichLift.annHi_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:46:10.928575+00:00
-- url     : https://prove2.me/theorems/d5405aa3-8f09-5ccf-b7ad-4ddb1c6c28ba
-- title:
--   Teich Lift: ann Hi nonneg
-- statement:
--   The Teich Lift construction uses the ann Hi nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L307-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ToUntiltFieldEqZeroIff.lean#L307-L307

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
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
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
omit hRE

theorem GroundTheory.PAdicHodge.TeichLift.annHi_nonneg (k : ℕ) : 0 ≤ annHi ρ0 k := by sorry
