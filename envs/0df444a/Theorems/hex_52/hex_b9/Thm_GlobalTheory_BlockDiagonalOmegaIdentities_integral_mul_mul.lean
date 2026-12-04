-- Prove2me | Theorems.hex_52.hex_b9.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_integral_mul_mul
-- name    : GlobalTheory.BlockDiagonalOmegaIdentities.integral_mul_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:44:22.518577+00:00
-- url     : https://prove2.me/theorems/52b9f4c7-acf9-5223-967f-d041935ef8d4
-- title:
--   Block Diagonal Omega Identities: integral mul mul
-- statement:
--   The Block Diagonal Omega Identities construction uses the integral mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L209-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L209-L217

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

theorem GlobalTheory.BlockDiagonalOmegaIdentities.integral_mul_mul {a d : ℕ} [MeasurableSpace k] [BorelSpace k] (ν : Measure k) [ν.IsAddHaarMeasure]
    (g : GL (Fin a) k) (M : GL (Fin d) k) (f : Matrix (Fin a) (Fin d) k → ℂ) :
    ∫ X, f (g.val * X * M.val) ∂(GlobalTheory.SplitWeil.volM ν (Fin a) (Fin d)) =
      apow (gdet g) (-(d : ℂ)) * apow (gdet M) (-(a : ℂ)) * ∫ X, f X ∂(GlobalTheory.SplitWeil.volM ν (Fin a) (Fin d)) := by sorry
