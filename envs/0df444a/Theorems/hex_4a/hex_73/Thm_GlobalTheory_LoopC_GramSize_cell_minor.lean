-- Prove2me | Theorems.hex_4a.hex_73.Thm_GlobalTheory_LoopC_GramSize_cell_minor
-- name    : GlobalTheory.LoopC.GramSize.cell_minor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:39:10.253971+00:00
-- url     : https://prove2.me/theorems/4a73d531-bb66-5f66-850f-4cf61161dacf
-- title:
--   Gram Size: cell minor
-- statement:
--   The Gram Size construction uses the cell minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L138-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L138-L239

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_c0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramRepresentativeSizeLeHHSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.GramSize
variable {K : Type} [Field K] {N n : ℕ}

theorem GlobalTheory.LoopC.GramSize.cell_minor {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (p : Point K (r + 1))
    (hp : IsInCell (ZhatOM Z) p) :
    ∃ (b₀ : Fin (r + 1)) (l : ℕ) (a t : K), l ≤ r ∧ a ≠ 0 ∧ t ≠ 0 ∧
      ((Z.submatrix Fin.castSucc id).submatrix id b₀.succAbove).det ^ 2 = (a * t ^ (r - l)) ^ 2 ∧
      leadMinorE Z l ^ 2 = a ^ 2 ∧ leadMinorE Z (r + 1) ^ 2 = (a * t ^ (r + 1 - l)) ^ 2 := by sorry
