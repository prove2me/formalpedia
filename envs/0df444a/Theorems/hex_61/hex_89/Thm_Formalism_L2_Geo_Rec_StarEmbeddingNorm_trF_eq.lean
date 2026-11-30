-- Prove2me | Theorems.hex_61.hex_89.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_trF_eq
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.trF_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:19:06.30259+00:00
-- url     : https://prove2.me/theorems/61895430-8481-5da7-932c-53dc8677cd4f
-- title:
--   Star Embedding Norm: tr F eq
-- statement:
--   The Star Embedding Norm construction uses the tr F eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L59-L62

import Definitions.hex_7b.hex_0e.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_SumUliftFinsetFinTwoExpand
import Definitions.hex_b0.hex_9f.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_TransferenceGivesSecondBound
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_9d.hex_03.Def_Formalism_LocalToGlobal_LatticeGeometry_RealizationNorms_MkTauEmbInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
variable (D : D7)

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.trF_eq (z : D.host.E) : Formalism.MainNotions.WeightFamilies.trF D z = ∑ v : InfinitePlace D.host.E, (v.embedding z).re := by sorry
