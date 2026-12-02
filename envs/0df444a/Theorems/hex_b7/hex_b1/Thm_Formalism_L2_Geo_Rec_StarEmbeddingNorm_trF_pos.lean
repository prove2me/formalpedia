-- Prove2me | Theorems.hex_b7.hex_b1.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_trF_pos
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.trF_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:43:29.805158+00:00
-- url     : https://prove2.me/theorems/b7b12bf5-12ca-5a62-8de2-53011b9c9664
-- title:
--   Star Embedding Norm: tr F pos
-- statement:
--   The Star Embedding Norm construction uses the tr F pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L224-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L224-L233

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
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open NumberField NumberField.InfinitePlace Module Matrix Formalism.BasicNotions
open scoped ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
attribute [local instance] starE
variable {D : D7} {n : ℕ}

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.trF_pos (χ : Matrix (Fin n) (Fin n) D.host.E) (hP : Formalism.MainNotions.WeightFamilies.PosDefE D χ)
    (ξ : Fin n → D.host.E) (hξ : ξ ≠ 0) : 0 < Formalism.MainNotions.WeightFamilies.trF D (Formalism.MainNotions.WeightFamilies.hform D χ ξ ξ) := by sorry
