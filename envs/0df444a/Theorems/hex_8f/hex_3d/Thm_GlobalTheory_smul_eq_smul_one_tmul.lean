-- Prove2me | Theorems.hex_8f.hex_3d.Thm_GlobalTheory_smul_eq_smul_one_tmul
-- name    : GlobalTheory.smul_eq_smul_one_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:10.261704+00:00
-- url     : https://prove2.me/theorems/8f3d3052-aa5c-4f5d-a483-b605739ec1b0
-- title:
--   Global Theory: smul eq smul one tmul
-- statement:
--   The Global Theory construction uses the smul eq smul one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L413-L416
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L413-L416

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

theorem GlobalTheory.smul_eq_smul_one_tmul {ε : D →ₐ[R] R} {Λ : D} (hΛ : Λ ∈ (RingHom.ker ε).annihilator)
    {T : K ⊗[R] D} (hT : T ∈ (RingHom.ker (augmentationBaseChange K ε)).annihilator) :
    algebraMap R K (ε Λ) • T = augmentationBaseChange K ε T • (1 : K) ⊗ₜ[R] Λ := by sorry
