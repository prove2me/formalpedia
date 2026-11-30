-- Prove2me | Theorems.hex_94.hex_ae.Thm_GlobalTheory_LengthCokernelFinrank_length_coker_eq_addVal_det
-- name    : GlobalTheory.LengthCokernelFinrank.length_coker_eq_addVal_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:23:08.135796+00:00
-- url     : https://prove2.me/theorems/94ae19c9-af70-5ff3-b505-71d57d94d12b
-- title:
--   Length Cokernel Finrank: length coker eq add Val det
-- statement:
--   The Length Cokernel Finrank construction uses the length coker eq add Val det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthEqTopOfFinrankNeZero.lean#L49-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/LengthEqTopOfFinrankNeZero.lean#L49-L94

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

theorem GlobalTheory.LengthCokernelFinrank.length_coker_eq_addVal_det [Module.Free R M] [Module.Finite R M] (f : M →ₗ[R] M) :
    Module.length R (M ⧸ LinearMap.range f) = addVal R (LinearMap.det f) := by sorry
