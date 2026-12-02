-- Prove2me | Theorems.hex_9c.hex_c8.Thm_GroundTheory_Global_ker_infiniteLocalSymbol
-- name    : GroundTheory.Global.ker_infiniteLocalSymbol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:29:50.509797+00:00
-- url     : https://prove2.me/theorems/9cc81cac-493a-5e64-90ab-046ac1361288
-- title:
--   Global: ker infinite Local Symbol
-- statement:
--   The Global construction uses the ker infinite Local Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean#L184-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Infinite.lean#L184-L207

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
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)] (v : InfinitePlace K)

theorem GroundTheory.Global.ker_infiniteLocalSymbol (w : v.placesOver L) :
    (infiniteLocalSymbol L v).ker = InfinitePlace.normSubgroup v (w : InfinitePlace L) := by sorry
