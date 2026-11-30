-- Prove2me | Theorems.hex_4f.hex_33.Thm_GlobalTheory_T_linearMapFibreRank_split_comp_surjective
-- name    : GlobalTheory.T.linearMapFibreRank_split_comp_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:03:08.020485+00:00
-- url     : https://prove2.me/theorems/4f33745c-2cdc-48d1-a23f-55b9dd6691ac
-- title:
--   T: linear Map Fibre Rank split comp surjective
-- statement:
--   The T construction uses the linear Map Fibre Rank split comp surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearMapFibreRankSplitCompSurjectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearMapFibreRankSplitCompSurjectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearMapFibreRankSplitCompSurjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_b5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearMapFibreRankSplitCompSurjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Coalgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.HTPair
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearMapFibreRank_split_comp_surjective : ∀ (O : Type) [CommRing O] (M : Type) [AddCommGroup M] [Module O M] (N : Type) [AddCommGroup N] [Module O N] (K : Type) [AddCommGroup K] [Module O K] [Module.Finite O M] [Module.Finite O N] (f : M →ₗ[O] N), (∀ (ρ : N →ₗ[O] M), (∀ m, ρ (f m) = m) → ∀ q, fibreRank f q = fibreDim M q) ∧ (∀ (g : N →ₗ[O] K) (q : PrimeSpectrum O), fibreRank g q = fibreDim N q → fibreRank (g ∘ₗ f) q = fibreRank f q) ∧ ((∀ q, fibreRank f q = fibreDim N q) → Function.Surjective f) ∧ (∀ [Module.Free O M] (q : PrimeSpectrum O), fibreDim M q = Module.finrank O M) := by sorry
