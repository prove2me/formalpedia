-- Prove2me | Theorems.hex_60.hex_1c.Thm_GlobalTheory_finrank_annihilator_ker
-- name    : GlobalTheory.finrank_annihilator_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:28:21.454137+00:00
-- url     : https://prove2.me/theorems/601ce8be-a49b-5f34-974d-a1804109b38a
-- title:
--   Global Theory: finrank annihilator ker
-- statement:
--   The Global Theory construction uses the finrank annihilator ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L359-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L359-L364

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
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem GlobalTheory.finrank_annihilator_ker {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FormallyUnramified K A] [Algebra.EssFiniteType K A] (ε : A →ₐ[K] K) :
    Module.finrank K ((RingHom.ker ε).annihilator.restrictScalars K) = 1 := by sorry
