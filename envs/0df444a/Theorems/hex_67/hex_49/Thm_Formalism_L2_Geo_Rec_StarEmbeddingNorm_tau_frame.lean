-- Prove2me | Theorems.hex_67.hex_49.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_tau_frame
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.tau_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:49:38.549706+00:00
-- url     : https://prove2.me/theorems/6749f482-5ef5-55c0-992c-4d556b8c21c0
-- title:
--   Star Embedding Norm: tau frame
-- statement:
--   The Star Embedding Norm construction uses the tau frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L107-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L107-L132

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

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.tau_frame {n : ℕ} (χ : Matrix (Fin n) (Fin n) D.host.E)
    (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det) (τ : D.what₂.Tau) :
    ∃ Y : Matrix (Fin n) (Fin n) ℂ, Y * Yᴴ = χ.map (DV.tauEmb D τ) ∧ IsUnit Y.det ∧
      ∀ y : Fin n → D.host.E, ∃ w : Fin n → ℂ, Formalism.MainNotions.WeightFamilies.embV D τ y = Y *ᵥ w ∧
        ∑ i, ‖w i‖ ^ 2 = ∑ i, ‖DualLatticeEmbeddings.fc Xf (ePl D τ) y i‖ ^ 2 := by sorry
