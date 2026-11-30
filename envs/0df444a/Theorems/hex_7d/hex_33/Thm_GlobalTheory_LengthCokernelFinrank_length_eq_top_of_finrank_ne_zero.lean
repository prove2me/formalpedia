-- Prove2me | Theorems.hex_7d.hex_33.Thm_GlobalTheory_LengthCokernelFinrank_length_eq_top_of_finrank_ne_zero
-- name    : GlobalTheory.LengthCokernelFinrank.length_eq_top_of_finrank_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:17:11.184057+00:00
-- url     : https://prove2.me/theorems/7d33e27b-9103-46e8-a205-51674a416294
-- title:
--   Length Cokernel Finrank: length eq top of finrank ne zero
-- statement:
--   The Length Cokernel Finrank construction uses the length eq top of finrank ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthEqTopOfFinrankNeZero.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthEqTopOfFinrankNeZero.lean#L30-L47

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
variable {M : Type u_2} [AddCommGroup M] [Module R M]

theorem GlobalTheory.LengthCokernelFinrank.length_eq_top_of_finrank_ne_zero [Module.Finite R M] (h : finrank R M ≠ 0) :
    Module.length R M = ⊤ := by sorry
