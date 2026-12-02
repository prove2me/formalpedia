-- Prove2me | Theorems.hex_6c.hex_50.Thm_Formalism_L2_Geo_Rec_StarEmbeddingNorm_span_E_top
-- name    : Formalism.L2.Geo.Rec.StarEmbeddingNorm.span_E_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:35:33.695578+00:00
-- url     : https://prove2.me/theorems/6c50bf1a-5263-58ae-bd69-ec926b506a3c
-- title:
--   Star Embedding Norm: span E top
-- statement:
--   The Star Embedding Norm construction uses the span E top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L235-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/RealizationNorms/MkTauEmbInjective.lean#L235-L281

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

theorem Formalism.L2.Geo.Rec.StarEmbeddingNorm.span_E_top (χ : Matrix (Fin n) (Fin n) D.host.E) (hP : Formalism.MainNotions.WeightFamilies.PosDefE D χ)
    (Xf : InfinitePlace D.host.E → Matrix (Fin n) (Fin n) ℂ)
    (hfr : ∀ v, Xf v * (Xf v)ᴴ = χ.map v.embedding) (hXf : ∀ v, IsUnit (Xf v).det)
    {m : ℕ} (x : Fin m → (Fin n → D.host.E))
    (hli : LinearIndependent ℝ fun j => Formalism.HermitianLatticesTheory.realize (Pi.basisFun D.host.E (Fin n)) Xf (x j))
    (hm : m = finrank ℝ (DualLatticeEmbeddings.Amb D.host.E n)) :
    Submodule.span D.host.E (Set.range x) = ⊤ := by sorry
