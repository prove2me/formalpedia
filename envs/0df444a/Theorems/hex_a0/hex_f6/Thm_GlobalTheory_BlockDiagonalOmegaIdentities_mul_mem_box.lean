-- Prove2me | Theorems.hex_a0.hex_f6.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_mul_mem_box
-- name    : GlobalTheory.BlockDiagonalOmegaIdentities.mul_mem_box
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:44:36.856485+00:00
-- url     : https://prove2.me/theorems/a0f6ca3c-6ff9-5d7c-aef7-90d15e6dfc5b
-- title:
--   Block Diagonal Omega Identities: mul mem box
-- statement:
--   The Block Diagonal Omega Identities construction uses the mul mem box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L82-L88

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
open GlobalTheory GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BlockDiagonalOmegaIdentities.mul_mem_box {a d : ℕ} (ϖ : kˣ) (m : ℕ) {C Y : Matrix (Fin a) (Fin d) k} {N : Matrix (Fin d) (Fin d) k}
    (hN : ∀ i j, N i j ∈ 𝒪[k]) (hY : Y ∈ box ϖ C (fun _ => m)) : Y * N ∈ box ϖ (C * N) (fun _ => m) := by sorry
