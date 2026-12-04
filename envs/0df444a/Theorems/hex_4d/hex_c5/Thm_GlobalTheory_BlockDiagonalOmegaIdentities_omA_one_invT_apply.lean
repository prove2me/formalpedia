-- Prove2me | Theorems.hex_4d.hex_c5.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_omA_one_invT_apply
-- name    : GlobalTheory.BlockDiagonalOmegaIdentities.omA_one_invT_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T17:45:47.887722+00:00
-- url     : https://prove2.me/theorems/4dc5e729-4594-51a9-ae07-adac97a2086b
-- title:
--   Block Diagonal Omega Identities: om A one inv T apply
-- statement:
--   The Block Diagonal Omega Identities construction uses the om A one inv T apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L45-L51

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

theorem GlobalTheory.BlockDiagonalOmegaIdentities.omA_one_invT_apply {a d : ℕ} (ν β : kˣ →* ℂˣ) (D : GL (Fin d) k) (Φ : Matrix (Fin a) (Fin d) k → ℂ)
    (Y : Matrix (Fin a) (Fin d) k) :
    omA ν β 1 (invT D) Φ Y = ((β (gdet D) : ℂ))⁻¹ * apow (gdet D) ((a : ℂ) / 2) * Φ (Y * D.val) := by sorry
