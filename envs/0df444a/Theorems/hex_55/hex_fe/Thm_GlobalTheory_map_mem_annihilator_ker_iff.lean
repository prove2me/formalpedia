-- Prove2me | Theorems.hex_55.hex_fe.Thm_GlobalTheory_map_mem_annihilator_ker_iff
-- name    : GlobalTheory.map_mem_annihilator_ker_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:46:14.62588+00:00
-- url     : https://prove2.me/theorems/55fe2559-067d-4902-bbf9-05124eaa5aa3
-- title:
--   Global Theory: map mem annihilator ker iff
-- statement:
--   The Global Theory construction uses the map mem annihilator ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L213-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L213-L219

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R : Type*} [CommRing R]
variable {D D' : Type*} [CommRing D] [Algebra R D] [CommRing D'] [Algebra R D']

theorem GlobalTheory.map_mem_annihilator_ker_iff {ε : D →ₐ[R] R} {ε' : D' →ₐ[R] R} (e : D ≃ₐ[R] D')
    (he : ∀ d, ε' (e d) = ε d) {Λ : D} :
    e Λ ∈ (RingHom.ker ε').annihilator ↔ Λ ∈ (RingHom.ker ε).annihilator := by sorry
