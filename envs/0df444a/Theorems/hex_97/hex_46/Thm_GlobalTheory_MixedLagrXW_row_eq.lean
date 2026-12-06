-- Prove2me | Theorems.hex_97.hex_46.Thm_GlobalTheory_MixedLagrXW_row_eq
-- name    : GlobalTheory.MixedLagrXW.row_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:34.41448+00:00
-- url     : https://prove2.me/theorems/9746a78d-31d1-542d-96cb-f60714d1bc5a
-- title:
--   Mixed Lagr XW: row eq
-- statement:
--   The Mixed Lagr XW construction uses the row eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L153-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairAdaptedPlanes.lean#L153-L162

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
import Definitions.hex_ca.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairAdaptedPlanes
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrXW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
  {H : Plane E n n₁} {H' : Plane E d d₁} {j₀ j₁ i₀ i₁ : ℕ}

theorem GlobalTheory.MixedLagrXW.row_eq (y : Fin n → E) (z₂ : Fin d₁ → E) (z : Matrix (Fin n₁) (Fin d₁) E) (i : Fin n) :
    (Matrix.vecMulVec y H'.x + Matrix.vecMulVec H.x (H'.ι *ᵥ z₂) + H.ι * z * H'.ιᵀ) i =
      y i • H'.x + H'.ι *ᵥ (H.x i • z₂ + (H.ι * z) i) + (0 : E) • H'.y := by sorry
