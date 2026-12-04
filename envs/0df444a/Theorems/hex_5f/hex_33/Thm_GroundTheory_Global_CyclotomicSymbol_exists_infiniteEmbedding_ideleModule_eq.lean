-- Prove2me | Theorems.hex_5f.hex_33.Thm_GroundTheory_Global_CyclotomicSymbol_exists_infiniteEmbedding_ideleModule_eq
-- name    : GroundTheory.Global.CyclotomicSymbol.exists_infiniteEmbedding_ideleModule_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:12:25.246463+00:00
-- url     : https://prove2.me/theorems/5f33c418-d80c-5972-ae90-13fc4a4c752c
-- title:
--   Cyclotomic Symbol: exists infinite Embedding idele Module eq
-- statement:
--   The Cyclotomic Symbol construction uses the exists infinite Embedding idele Module eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L126-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/CyclotomicImage.lean#L126-L159

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K : FiniteSubfield)
variable {F : Type*} [Field F] [NumberField F]

theorem GroundTheory.Global.CyclotomicSymbol.exists_infiniteEmbedding_ideleModule_eq (t : {r : ℝ // 0 < r}) :
    ∃ (w : InfinitePlace F) (z : (w.Completion)ˣ),
      IdeleGroup.ideleModule F (infiniteEmbedding w z) = t ∧
        ∀ hw : w.IsReal, 0 < InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (z : w.Completion) := by sorry
