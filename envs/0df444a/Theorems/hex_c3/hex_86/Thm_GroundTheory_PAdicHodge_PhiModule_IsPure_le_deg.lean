-- Prove2me | Theorems.hex_c3.hex_86.Thm_GroundTheory_PAdicHodge_PhiModule_IsPure_le_deg
-- name    : GroundTheory.PAdicHodge.PhiModule.IsPure.le_deg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:13.891758+00:00
-- url     : https://prove2.me/theorems/c386a0d0-89ec-5321-b1b6-7521024d37ca
-- title:
--   Is Pure: le deg
-- statement:
--   The Is Pure construction uses the le deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L143-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeRobbaPure.lean#L143-L160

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

theorem GroundTheory.PAdicHodge.PhiModule.IsPure.le_deg {Φ : M →ₛₗ[F.phi] M} {s : ℚ} (h : IsPure F Φ s) {N : Submodule (Robba K) M}
    (hN : IsStable Φ N) [Module.IsTorsionFree (Robba K) (M ⧸ N)] [Module.Free (Robba K) N]
    [Module.Finite (Robba K) N] :
    s * finrank (Robba K) N ≤ deg F.unitOrd (restrict Φ N hN) := by sorry
