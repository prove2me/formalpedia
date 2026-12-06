-- Prove2me | Theorems.hex_8c.hex_96.Thm_GroundTheory_Global_IdeleClassLimit_abstractSymbol_mk_finiteEmbedding
-- name    : GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_finiteEmbedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:05:38.192001+00:00
-- url     : https://prove2.me/theorems/8c9692db-5e59-5166-8104-9f25efb8e768
-- title:
--   Idele Class Limit: abstract Symbol mk finite Embedding
-- statement:
--   The Idele Class Limit construction uses the abstract Symbol mk finite Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L234-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/FinitePlaces.lean#L234-L275

import Mathlib
import Definitions.hex_85.hex_77.Def_GroundTheory_GlobalFields_GlobalReciprocity_Layers
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_fb.hex_87.Def_GroundTheory_GlobalFields_GlobalReciprocity_DegreeLift
import Definitions.hex_49.hex_ce.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_PowInvariant
import Definitions.hex_5d.hex_1b.Def_GroundTheory_GlobalFields_GlobalReciprocity_FinitePlaces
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
open IsDedekindDomain NumberField IntermediateField GroundTheory.LocalField.Abstract IdeleGroup SemiLocal
open scoped Pointwise GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield _root_.GroundTheory.Global.Cyclotomic ProfiniteInteger
variable (K L : FiniteSubfield) [hKL : Fact (K ≤ L)]
  [hN : (L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]
  [IsMulCommutative (L.1 ≃ₐ[K.1] L.1)]

theorem GroundTheory.Global.IdeleClassLimit.abstractSymbol_mk_finiteEmbedding (v : HeightOneSpectrum (𝓞 K.1))
    (x : (v.adicCompletion K.1)ˣ) :
    abstractSymbol K L (IdeleClassGroup.mk K.1 (finiteEmbedding v x)) =
      Abelianization.of (localSymbol L.1 v x) := by sorry
