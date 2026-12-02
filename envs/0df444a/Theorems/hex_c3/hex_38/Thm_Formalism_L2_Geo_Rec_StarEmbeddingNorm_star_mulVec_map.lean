-- Prove2me | Theorems.hex_c3.hex_38.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_star_mulVec_map
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.star_mulVec_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:43:29.6751+00:00
-- url     : https://prove2.me/theorems/c338247d-c1b7-5f86-b23d-eb87efaf87aa
-- title:
--   Star Embedding Norm: star mul Vec map
-- statement:
--   The Star Embedding Norm construction uses the star mul Vec map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L100-L105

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

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.star_mulVec_map {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    star (M *ᵥ w) = M.map star *ᵥ star w := by sorry
