-- Prove2me | Theorems.hex_a2.hex_84.Thm_GlobalTheory_CycFr_padicInt_algebraMap_injective_of_charZero
-- name    : GlobalTheory.CycFr.padicInt_algebraMap_injective_of_charZero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:21:59.44437+00:00
-- url     : https://prove2.me/theorems/a2840f2b-b4c7-4fb7-b34b-18e30d685a8d
-- title:
--   Cyc Fr: padic Int algebra Map injective of char Zero
-- statement:
--   The Cyc Fr construction uses the padic Int algebra Map injective of char Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntAlgebraMapInjectiveOfCharZero.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PadicIntAlgebraMapInjectiveOfCharZero.lean#L8-L17

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_8c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntAlgebraMapInjectiveOfCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr

theorem GlobalTheory.CycFr.padicInt_algebraMap_injective_of_charZero {l : ℕ} [Fact l.Prime] (O : Type) [CommRing O]
    [IsDomain O] [CharZero O] [Algebra ℤ_[l] O] : Function.Injective (algebraMap ℤ_[l] O) := by sorry
