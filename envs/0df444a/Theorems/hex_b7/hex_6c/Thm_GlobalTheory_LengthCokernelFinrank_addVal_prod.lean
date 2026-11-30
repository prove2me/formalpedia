-- Prove2me | Theorems.hex_b7.hex_6c.Thm_GlobalTheory_LengthCokernelFinrank_addVal_prod
-- name    : GlobalTheory.LengthCokernelFinrank.addVal_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:05.984274+00:00
-- url     : https://prove2.me/theorems/b76c5fd7-eba8-54ad-8564-2ad295586776
-- title:
--   Length Cokernel Finrank: add Val prod
-- statement:
--   The Length Cokernel Finrank construction uses the add Val prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthEqTopOfFinrankNeZero.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthEqTopOfFinrankNeZero.lean#L21-L26

import Mathlib
import Definitions.hex_63.hex_88.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthEqTopOfFinrankNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.LengthCokernelFinrank
open Module Submodule IsDiscreteValuationRing
variable {R : Type u_1} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.LengthCokernelFinrank.addVal_prod {ι : Type*} (s : Finset ι) (a : ι → R) :
    addVal R (∏ i ∈ s, a i) = ∑ i ∈ s, addVal R (a i) := by sorry
