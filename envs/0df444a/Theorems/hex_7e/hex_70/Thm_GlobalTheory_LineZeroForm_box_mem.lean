-- Prove2me | Theorems.hex_7e.hex_70.Thm_GlobalTheory_LineZeroForm_box_mem
-- name    : GlobalTheory.LineZeroForm.box_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:57.777696+00:00
-- url     : https://prove2.me/theorems/7e70df76-5b2e-5aca-b1a8-d48a9a5a8c37
-- title:
--   Line Zero Form: box mem
-- statement:
--   The Line Zero Form construction uses the box mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L54-L63

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSumSplitTensor
import Definitions.hex_bc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonrealCharFunctionalUnique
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

theorem GlobalTheory.LineZeroForm.box_mem {φ : Matrix (Fin a) (Fin a) k → ℂ} {φ' : Matrix (Fin a) (Fin b) k → ℂ}
    (h : φ ∈ SB (Matrix (Fin a) (Fin a) k)) (h' : φ' ∈ SB (Matrix (Fin a) (Fin b) k)) :
    box φ φ' ∈ SB (Matrix (Fin a) (Fin (a + b)) k) := by sorry
