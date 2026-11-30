-- Prove2me | Theorems.hex_d1.hex_c0.Thm_GroundTheory_Global_algebraMap_localSymbol_apply
-- name    : GroundTheory.Global.algebraMap_localSymbol_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:25:56.979115+00:00
-- url     : https://prove2.me/theorems/d1c09386-733a-5612-854d-b7da82da6392
-- title:
--   Global: algebra Map local Symbol apply
-- statement:
--   The Global construction uses the algebra Map local Symbol apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L229-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RangeFiniteLocalNormLeKerLocalSymbol.lean#L229-L234

import Mathlib
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_df.hex_e4.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormGroups
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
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
open IsDedekindDomain NumberField SemiLocal
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (v : HeightOneSpectrum (𝓞 K))
variable [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.Global.algebraMap_localSymbol_apply (w : PlacesOver L v) (x : (v.adicCompletion K)ˣ) (l : L) :
    algebraMap L (w.1.adicCompletion L) (localSymbol L v x l) =
      normResidueSymbol (v.adicCompletion K) (w.1.adicCompletion L) x
        (algebraMap L (w.1.adicCompletion L) l) := by sorry
