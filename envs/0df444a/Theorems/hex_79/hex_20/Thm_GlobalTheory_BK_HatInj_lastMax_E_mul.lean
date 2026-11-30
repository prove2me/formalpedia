-- Prove2me | Theorems.hex_79.hex_20.Thm_GlobalTheory_BK_HatInj_lastMax_E_mul
-- name    : GlobalTheory.BK.HatInj.lastMax_E_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:54:02.92081+00:00
-- url     : https://prove2.me/theorems/79209dd4-44b3-4f7d-872e-105a1c3d93a2
-- title:
--   Hat Inj: last Max E mul
-- statement:
--   The Hat Inj construction uses the last Max E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean#L47-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLastMaxOfMem.lean#L47-L99

import Mathlib
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_0c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLastMaxOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BK PowerSeries Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.HatInj
variable {K : Type} [NormedField K] [IsUltrametricDist K] (l e : ℕ) [Fact l.Prime]
  [NormedAlgebra ℚ_[l] K] [NeZero e]

theorem GlobalTheory.BK.HatInj.lastMax_E_mul {h : K⟦X⟧} {d : ℕ}
    (H : LastMax (fun n => ‖coeff n h‖ * rad l (1 / e) ^ n) d) :
    LastMax (fun n => ‖coeff n (E K l e * h)‖ * rad l (1 / e) ^ n) (d + e) := by sorry
