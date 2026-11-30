-- Prove2me | Theorems.hex_5d.hex_9b.Thm_GlobalTheory_BK_OrbitBound_mp_pos
-- name    : GlobalTheory.BK.OrbitBound.mp_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:29.132946+00:00
-- url     : https://prove2.me/theorems/5d9bb8e1-6daf-5b6e-b278-ee6801aeb332
-- title:
--   Orbit Bound: mp pos
-- statement:
--   The Orbit Bound construction uses the mp pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxFrobeniusOrbitLengthDiffBoundsZmod.lean#L21-L24

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu

theorem GlobalTheory.BK.OrbitBound.mp_pos (x : ZMod e) : 0 < minimalPeriod (fun y => u * y) x := by sorry
