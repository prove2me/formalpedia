-- Prove2me | Theorems.hex_4d.hex_a4.Thm_GlobalTheory_LoopC_GramSize_sub_mul
-- name    : GlobalTheory.LoopC.GramSize.sub_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:54:02.984049+00:00
-- url     : https://prove2.me/theorems/4da4834c-2088-512f-acdc-1d11d9857fcd
-- title:
--   Gram Size: sub mul
-- statement:
--   The Gram Size construction uses the sub mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramRepresentativeSizeLeHHSq.lean#L15-L28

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

theorem GlobalTheory.LoopC.GramSize.sub_mul (A B : Matrix (Fin N) (Fin N) K) (I J M : Fin n → Fin N) (hM : Function.Injective M)
    (h : ∀ i j k, k ∉ Set.range M → A (I i) k * B k (J j) = 0) :
    (A * B).submatrix I J = A.submatrix I M * B.submatrix M J := by sorry
