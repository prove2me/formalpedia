-- Prove2me | Theorems.hex_4a.hex_96.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_exists_im_ne
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.exists_im_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:43:30.658617+00:00
-- url     : https://prove2.me/theorems/4a96ba2c-a81d-5129-9a23-763e238cf6ef
-- title:
--   Star Embedding Norm: exists im ne
-- statement:
--   The Star Embedding Norm construction uses the exists im ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L75-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L75-L83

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
attribute [local instance] starE
variable {D}

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.exists_im_ne (v : InfinitePlace D.host.E) : ∃ z, (v.embedding z).im ≠ 0 := by sorry
