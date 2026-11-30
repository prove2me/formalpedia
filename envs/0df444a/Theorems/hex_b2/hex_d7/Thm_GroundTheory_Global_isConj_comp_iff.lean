-- Prove2me | Theorems.hex_b2.hex_d7.Thm_GroundTheory_Global_isConj_comp_iff
-- name    : GroundTheory.Global.isConj_comp_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:28:34.971541+00:00
-- url     : https://prove2.me/theorems/b2d72a64-e6ee-5a82-b9a9-7a59fa288fe5
-- title:
--   Global: is Conj comp iff
-- statement:
--   The Global construction uses the is Conj comp iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean#L39-L51

import Mathlib
import Definitions.hex_5c.hex_42.Def_GroundTheory_GlobalFields_InfiniteNormIndex_LocalSymbol
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_d3.hex_ac.Def_GroundTheory_GlobalFields_NormResidueSymbol_Infinite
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding
open scoped NumberField.LiesOver ComplexConjugate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem GroundTheory.Global.isConj_comp_iff [IsMulCommutative (L ≃ₐ[K] L)] {φ : L →+* ℂ} {σ ν : L ≃ₐ[K] L} :
    IsConj (φ.comp (ν : L →+* L)) σ ↔ IsConj φ σ := by sorry
