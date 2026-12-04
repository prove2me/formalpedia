-- Prove2me | Theorems.hex_52.hex_cd.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_infiniteEmbedding_of_not_isReal
-- name    : GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_infiniteEmbedding_of_not_isReal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:43.328668+00:00
-- url     : https://prove2.me/theorems/52cdc92e-ce8d-57b6-a8f1-dc008cf1dc94
-- title:
--   Idele Class Limit: abstract Symbol mk infinite Embedding of not is Real
-- statement:
--   The Idele Class Limit construction uses the abstract Symbol mk infinite Embedding of not is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean#L301-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/RealPlaces.lean#L301-L319

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal] [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]

theorem GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_infiniteEmbedding_of_not_isReal (v : InfinitePlace K.1) (hv : ¬ v.IsReal)
    (x : v.Completionˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (infiniteEmbedding v x)) = 1 := by sorry
