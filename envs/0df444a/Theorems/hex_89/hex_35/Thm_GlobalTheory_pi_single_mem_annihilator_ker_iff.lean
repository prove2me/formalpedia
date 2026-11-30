-- Prove2me | Theorems.hex_89.hex_35.Thm_GlobalTheory_pi_single_mem_annihilator_ker_iff
-- name    : GlobalTheory.pi_single_mem_annihilator_ker_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:27:02.219785+00:00
-- url     : https://prove2.me/theorems/89356b7b-ad85-4ee1-9333-307a12a74d5d
-- title:
--   Global Theory: pi single mem annihilator ker iff
-- statement:
--   The Global Theory construction uses the pi single mem annihilator ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L226-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L226-L234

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

theorem GlobalTheory.pi_single_mem_annihilator_ker_iff {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] {i : ι} {ε : A i →ₐ[R] R} {Λ : A i} :
    Pi.single i Λ ∈ (RingHom.ker (ε.comp (Pi.evalAlgHom R A i))).annihilator ↔
      Λ ∈ (RingHom.ker ε).annihilator := by sorry
