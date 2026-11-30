-- Prove2me | Theorems.hex_c3.hex_90.Thm_GlobalTheory_hermitian_dotProduct_mulVec_star_swap
-- name    : GlobalTheory.hermitian_dotProduct_mulVec_star_swap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:35:12.472065+00:00
-- url     : https://prove2.me/theorems/c390b257-da9f-56b3-9214-26f5aedec0c7
-- title:
--   Global Theory: hermitian dot Product mul Vec star swap
-- statement:
--   The Global Theory construction uses the hermitian dot Product mul Vec star swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDotProductMulVecStarSwap.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDotProductMulVecStarSwap.lean#L9-L18

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_53.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDotProductMulVecStarSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.hermitian_dotProduct_mulVec_star_swap {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ)
    (hH : H.IsHermitian) (x y : Fin g → ℂ) :
    y ⬝ᵥ H.mulVec (star x) = (starRingEnd ℂ) (x ⬝ᵥ H.mulVec (star y)) := by sorry
