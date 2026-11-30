-- Prove2me | Theorems.hex_55.hex_54.Thm_GlobalTheory_one_tmul_mem_annihilator_ker_iff
-- name    : GlobalTheory.one_tmul_mem_annihilator_ker_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:34:47.106258+00:00
-- url     : https://prove2.me/theorems/5554ccc4-0f99-473a-94ac-642f322c73cd
-- title:
--   Global Theory: one tmul mem annihilator ker iff
-- statement:
--   The Global Theory construction uses the one tmul mem annihilator ker iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L403-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L403-L411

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
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}

theorem GlobalTheory.one_tmul_mem_annihilator_ker_iff (hD : Function.Injective fun d : D => (1 : K) ⊗ₜ[R] d)
    {ε : D →ₐ[R] R} {Λ : D} :
    (1 : K) ⊗ₜ[R] Λ ∈ (RingHom.ker (augmentationBaseChange K ε)).annihilator ↔
      Λ ∈ (RingHom.ker ε).annihilator := by sorry
