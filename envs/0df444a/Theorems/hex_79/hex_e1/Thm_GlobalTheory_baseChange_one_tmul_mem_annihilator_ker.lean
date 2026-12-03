-- Prove2me | Theorems.hex_79.hex_e1.Thm_GlobalTheory_baseChange_one_tmul_mem_annihilator_ker
-- name    : GlobalTheory.baseChange_one_tmul_mem_annihilator_ker
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:13:35.277399+00:00
-- url     : https://prove2.me/theorems/79e1bc45-3b95-4a61-8b93-ba2105f0e8df
-- title:
--   Global Theory: base Change one tmul mem annihilator ker
-- statement:
--   The Global Theory construction uses the base Change one tmul mem annihilator ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L489-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L489-L504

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
open CartierDual
variable {R K H M M' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module K M'] [IsScalarTower R K M']
variable [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H] [IsCocomm R H]

theorem GlobalTheory.baseChange_one_tmul_mem_annihilator_ker {Λ : CartierDual R H}
    (hΛ : Λ ∈ (RingHom.ker (counitAlgHom R (CartierDual R H))).annihilator) :
    baseChangeLinear R K H (1 ⊗ₜ Λ) ∈
      (RingHom.ker (counitAlgHom K (CartierDual K (K ⊗[R] H)))).annihilator := by sorry
