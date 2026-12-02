-- Prove2me | Theorems.hex_ae.hex_a6.Thm_GroundTheory_Global_restrictNormal_restrictScalars_conjAt
-- name    : GroundTheory.Global.restrictNormal_restrictScalars_conjAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:05.22854+00:00
-- url     : https://prove2.me/theorems/aea665b4-3f79-522e-85d1-61fddf4e743e
-- title:
--   Global: restrict Normal restrict Scalars conj At
-- statement:
--   The Global construction uses the restrict Normal restrict Scalars conj At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/FunctorialInfinite.lean#L52-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/FunctorialInfinite.lean#L52-L66

import Mathlib
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_cd.hex_fa.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_CompletionsOverBasisRepr
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_c9.hex_26.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialInfinite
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
open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
  NumberField.ComplexEmbedding IdeleGroup
open scoped NumberField.LiesOver
noncomputable section
variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
variable {L L' : Type*} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra K L]
  [Algebra K L'] [Algebra K' L'] [Algebra L L'] [IsScalarTower K K' L'] [IsScalarTower K L L']
omit [NumberField K] [NumberField K'] [NumberField L] [NumberField L']

theorem GroundTheory.Global.restrictNormal_restrictScalars_conjAt [IsGalois K L] [IsGalois K' L']
    (u' : InfinitePlace L') (hv : (u'.comap (algebraMap K' L')).IsReal) :
    ((conjAt K' u').restrictScalars K).restrictNormal L = conjAt K (u'.comap (algebraMap L L')) := by sorry
