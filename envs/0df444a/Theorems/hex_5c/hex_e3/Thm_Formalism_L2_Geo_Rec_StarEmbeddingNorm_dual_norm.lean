-- Prove2me | Theorems.hex_5c.hex_e3.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_dual_norm
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.dual_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:48.43815+00:00
-- url     : https://prove2.me/theorems/5ce374ba-1f75-5e81-a588-3691b5a6d233
-- title:
--   Star Embedding Norm: dual norm
-- statement:
--   The Star Embedding Norm construction uses the dual norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L210-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L210-L222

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

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.dual_norm (χ : Matrix (Fin n) (Fin n) D.host.E) (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det)
    (Xc : Submodule (𝓞 D.host.E) (Fin n → D.host.E))
    (hX : Submodule.span D.host.E (Xc : Set (Fin n → D.host.E)) = ⊤) (c1 : ℝ)
    (hnk : ∀ xi ∈ Formalism.MainNotions.WeightFamilies.dualZ D Xc, xi ≠ 0 → c1 < Formalism.MainNotions.WeightFamilies.trF D (Formalism.MainNotions.WeightFamilies.hform D χ xi xi))
    (y : DualLatticeEmbeddings.Amb D.host.E n) (hy : y ∈ Formalism.HadamardInequality.zdual (DualLatticeEmbeddings.Mz Xf Xc)) (hy0 : y ≠ 0) :
    4 * c1 < ‖y‖ ^ 2 := by sorry
