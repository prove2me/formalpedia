-- Prove2me | Theorems.hex_60.hex_3c.Thm_GroundTheory_Global_artinMap_finiteEmbedding_apply
-- name    : GroundTheory.Global.artinMap_finiteEmbedding_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:23.513474+00:00
-- url     : https://prove2.me/theorems/603cb392-25ef-59de-a0a5-92101dac92a1
-- title:
--   Global: artin Map finite Embedding apply
-- statement:
--   The Global construction uses the artin Map finite Embedding apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalArtinMap/ArtinMap.lean#L139-L149

import Mathlib
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_56.hex_2b.Def_GroundTheory_LocalFields_MaximalAbelianExtension
import Definitions.hex_9b.hex_88.Def_GroundTheory_GlobalFields_GlobalArtinMap_ArtinMap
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
open IsDedekindDomain NumberField IntermediateField IdeleGroup GroundTheory.LocalField SemiLocal
noncomputable section
universe u
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]

theorem GroundTheory.Global.artinMap_finiteEmbedding_apply (v : HeightOneSpectrum (𝓞 K)) (w : PlacesOver L v)
    {Ωv : Type*} [Field Ωv] [Algebra (v.adicCompletion K) Ωv] [IsSepClosure (v.adicCompletion K) Ωv]
    (ι : w.1.adicCompletion L →ₐ[v.adicCompletion K] Ωv) (a : (v.adicCompletion K)ˣ) (l : L) :
    ι (algebraMap L (w.1.adicCompletion L)
        (restrictAb L (le_maximalAbelianExtension L)
          (artinMap K Ω (IdeleClassGroup.mk K (finiteEmbedding v a))) l)) =
      ((localArtinMap (v.adicCompletion K) Ωv a
        ⟨ι (algebraMap L (w.1.adicCompletion L) l), apply_mem_maximalAbelianExtension ι _⟩ :
          maximalAbelianExtension (v.adicCompletion K) Ωv) : Ωv) := by sorry
