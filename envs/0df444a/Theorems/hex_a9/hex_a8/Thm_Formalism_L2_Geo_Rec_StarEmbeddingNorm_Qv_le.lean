-- Prove2me | Theorems.hex_a9.hex_a8.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_Qv_le
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.Qv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:35:46.882891+00:00
-- url     : https://prove2.me/theorems/a9a8ab85-2f05-5791-9a60-a67a433d6ca1
-- title:
--   Star Embedding Norm: Qv le
-- statement:
--   The Star Embedding Norm construction uses the Qv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L147-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L147-L170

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
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.Rec Formalism.L2.Geo.Rec.StarEmbeddingNorm
attribute [local instance] starE
variable {D : D7} {n : ℕ}

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.Qv_le (χ : Matrix (Fin n) (Fin n) D.host.E) (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det)
    (b : Formalism.MainNotions.WeightFamilies.BForm D n) (hb : ∀ τ, (b τ).PosSemidef) (y : Fin n → D.host.E) :
    Formalism.MainNotions.WeightFamilies.Qv D b y ≤
      Formalism.MainNotions.WeightFamilies.pairB D χ b * ‖Formalism.HermitianLatticesTheory.realize (Pi.basisFun D.host.E (Fin n)) Xf y‖ ^ 2 := by sorry
