-- Prove2me | Theorems.hex_7c.hex_2e.Thm_GlobalTheory_LineZeroForm_submatrix_mul_diagR
-- name    : GlobalTheory.LineZeroForm.submatrix_mul_diagR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:00:30.657038+00:00
-- url     : https://prove2.me/theorems/7c2ecb8f-e66a-5f25-88b6-281cf83bb9f7
-- title:
--   Line Zero Form: submatrix mul diag R
-- statement:
--   The Line Zero Form construction uses the submatrix mul diag R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L84-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L84-L96

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSumSplitTensor
import Definitions.hex_bc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonrealCharFunctionalUnique
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LineZeroForm
open Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {a b : ℕ}

theorem GlobalTheory.LineZeroForm.submatrix_mul_diagR (Y : Matrix (Fin a) (Fin (a + b)) k) (g : GL (Fin a) k) :
    (Y * diagR g : Matrix (Fin a) (Fin (a + b)) k).submatrix id finSumFinEquiv =
      fromCols (toCols₁ (Y.submatrix id finSumFinEquiv) * g.1) (toCols₂ (Y.submatrix id finSumFinEquiv)) := by sorry
