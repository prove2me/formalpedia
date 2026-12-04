-- Prove2me | Theorems.hex_5f.hex_0e.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_isSemistable
-- name    : GroundTheory.PAdicHodge.PhiModule.IsPure.isSemistable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:42.864785+00:00
-- url     : https://prove2.me/theorems/5f0eb9d9-56ae-5cd6-ad7a-75b0d9ba24ff
-- title:
--   Is Pure: is Semistable
-- statement:
--   The Is Pure construction uses the is Semistable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L179-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L179-L194

import Mathlib
import Definitions.hex_df.hex_62.Def_GroundTheory_PAdicHodge_SlopeRobbaDegree
import Definitions.hex_4f.hex_63.Def_GroundTheory_PAdicHodge_SlopeRobbaPure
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
open Filter Topology Module Matrix
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)]
open GroundTheory.PAdicHodge.PhiModule
variable {M : Type*} [AddCommGroup M] [Module (Robba K) M]
variable (F : FrobeniusLift K)
variable [Module.Free (Robba K) M] [Module.Finite (Robba K) M] {F}

theorem GroundTheory.PAdicHodge.PhiModule.IsPure.isSemistable {Φ : M →ₛₗ[F.phi] M} {s : ℚ} (h : IsPure F Φ s) :
    IsSemistable F Φ := by sorry
