-- Prove2me | Theorems.hex_96.hex_9a.Thm_P2M_GlobalTheory_CxForm_RealPull_cjCoef___1d0a91eb45eb
-- name    : P2M_GlobalTheory_CxForm_RealPull_cjCoef___1d0a91eb45eb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:26:20.514497+00:00
-- url     : https://prove2.me/theorems/969abe8d-6bb1-4b4d-be20-ab26f44c6a4d
-- title:
--   P2 M Global Theory Cx Form Real Pull cj Coef   1d0a91eb45eb: P2 M Global Theory Cx Form Real Pull cj Coef   1d0a91eb45eb
-- statement:
--   The P2 M Global Theory Cx Form Real Pull cj Coef   1d0a91eb45eb construction uses the P2 M Global Theory Cx Form Real Pull cj Coef   1d0a91eb45eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackPreservesRealForm.lean#L50-L57

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}

theorem P2M_GlobalTheory_CxForm_RealPull_cjCoef___1d0a91eb45eb (u : Fin n ⊕ Fin n → ℂ) :
    cjCoef n (ExteriorAlgebra.ι ℂ u) = ExteriorAlgebra.ι ℂ (fun i => conj (u i)) := by sorry

alias «GlobalTheory».«CxForm».«RealPull».«cjCoef_ι» := P2M_GlobalTheory_CxForm_RealPull_cjCoef___1d0a91eb45eb
