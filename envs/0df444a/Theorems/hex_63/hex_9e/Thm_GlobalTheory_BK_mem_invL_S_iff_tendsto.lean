-- Prove2me | Theorems.hex_63.hex_9e.Thm_GlobalTheory_BK_mem_invL_S_iff_tendsto
-- name    : GlobalTheory.BK.mem_invL_S_iff_tendsto
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:36:10.810255+00:00
-- url     : https://prove2.me/theorems/639e805f-cabf-4bae-9423-1bf538cb357d
-- title:
--   BK: mem inv L S iff tendsto
-- statement:
--   The BK construction uses the mem inv L S iff tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemInvLSIffTendsto.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemInvLSIffTendsto.lean#L8-L34

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_c4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemInvLSIffTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK

theorem GlobalTheory.BK.mem_invL_S_iff_tendsto (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [Algebra O K] [IsUnitBall O K] (l e : ℕ) [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e]
    [CompleteSpace K] (f : K⟦X⟧) :
    f ∈ invL l (S O K e) ↔ Tendsto (fun n => ‖coeff n f‖ * wS K e n) atTop (𝓝 0) := by sorry
