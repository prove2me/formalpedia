-- Prove2me | Theorems.hex_bb.hex_b0.Thm_GroundTheory_Global_completionAlgHom_algebraMap
-- name    : GroundTheory.Global.completionAlgHom_algebraMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:54.045126+00:00
-- url     : https://prove2.me/theorems/bbb0c35f-4857-58e7-a733-48b0a66b5497
-- title:
--   Global: completion Alg Hom algebra Map
-- statement:
--   The Global construction uses the completion Alg Hom algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RestrictNormalInfiniteLocalSymbol.lean#L43-L47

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

theorem GroundTheory.Global.completionAlgHom_algebraMap (u : PlacesOver M v) (l : L) :
    completionAlgHom L M v u (algebraMap L ((belowPlace L M v u).1.adicCompletion L) l) =
      algebraMap M (u.1.adicCompletion M) (algebraMap L M l) := by sorry
