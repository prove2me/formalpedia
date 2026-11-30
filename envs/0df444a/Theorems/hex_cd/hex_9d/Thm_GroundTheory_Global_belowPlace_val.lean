-- Prove2me | Theorems.hex_cd.hex_9d.Thm_GroundTheory_Global_belowPlace_val
-- name    : GroundTheory.Global.belowPlace_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:47:52.360031+00:00
-- url     : https://prove2.me/theorems/cd9df8e1-328c-5dec-afe5-8f1a2a175687
-- title:
--   Global: below Place val
-- statement:
--   The Global construction uses the below Place val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L29-L30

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
omit [NumberField K] [NumberField L] [NumberField M]

theorem GroundTheory.Global.belowPlace_val (u : PlacesOver M v) : (belowPlace L M v u).1 = below L u.1 := by sorry
