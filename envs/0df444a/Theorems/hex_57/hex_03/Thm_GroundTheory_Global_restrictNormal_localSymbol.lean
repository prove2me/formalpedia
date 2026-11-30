-- Prove2me | Theorems.hex_57.hex_03.Thm_GroundTheory_Global_restrictNormal_localSymbol
-- name    : GroundTheory.Global.restrictNormal_localSymbol
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:48:00.786752+00:00
-- url     : https://prove2.me/theorems/570374a2-f842-55a6-a27d-57fe1a1f82f8
-- title:
--   Global: restrict Normal local Symbol
-- statement:
--   The Global construction uses the restrict Normal local Symbol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L52-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L52-L71

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_d3.hex_54.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_InfiniteAdeleRingMapInfiniteAdeleRingMap
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.ComplexEmbedding
  SemiLocal AdeleBaseChange IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L M : Type*) [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
variable (v : HeightOneSpectrum (𝓞 K))
variable [IsGalois K L] [IsGalois K M] [IsMulCommutative (L ≃ₐ[K] L)]
  [IsMulCommutative (M ≃ₐ[K] M)]

theorem GroundTheory.Global.restrictNormal_localSymbol (x : (v.adicCompletion K)ˣ) :
    (localSymbol M v x).restrictNormal L = localSymbol L v x := by sorry
