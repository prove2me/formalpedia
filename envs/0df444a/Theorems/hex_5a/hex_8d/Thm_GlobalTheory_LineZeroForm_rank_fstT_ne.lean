-- Prove2me | Theorems.hex_5a.hex_8d.Thm_GlobalTheory_LineZeroForm_rank_fstT_ne
-- name    : GlobalTheory.LineZeroForm.rank_fstT_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:23.655314+00:00
-- url     : https://prove2.me/theorems/5a8d7635-0de4-51d1-8534-8f18d4db8d6e
-- title:
--   Line Zero Form: rank fst T ne
-- statement:
--   The Line Zero Form construction uses the rank fst T ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L156-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L156-L174

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSumSplitTensor
import Definitions.hex_bc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonrealCharFunctionalUnique
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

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
noncomputable section
open GlobalTheory GlobalTheory.LineZeroForm
open Matrix

theorem GlobalTheory.LineZeroForm.rank_fstT_ne {k : Type} [Field k] {a b : ℕ} (ℓ : Fin a → k) (hℓ : ℓ ≠ 0)
    (Y : Matrix (Fin a) (Fin (a + b)) k) (hY : Matrix.vecMul ℓ Y = 0) : (fstT Y).rank ≠ a := by sorry
