-- Prove2me | Theorems.hex_53.hex_7c.Thm_GlobalTheory_existsUnique_mem_annihilator_ker
-- name    : GlobalTheory.existsUnique_mem_annihilator_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:56:19.034247+00:00
-- url     : https://prove2.me/theorems/537cbbbe-457b-5aaa-a1f0-380327b32e13
-- title:
--   Global Theory: exists Unique mem annihilator ker
-- statement:
--   The Global Theory construction uses the exists Unique mem annihilator ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L340-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L340-L357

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

theorem GlobalTheory.existsUnique_mem_annihilator_ker [Algebra.FormallyUnramified R A]
    [Algebra.EssFiniteType R A] (ε : A →ₐ[R] R) :
    ∃! e, e ∈ (RingHom.ker ε).annihilator ∧ ε e = 1 := by sorry
