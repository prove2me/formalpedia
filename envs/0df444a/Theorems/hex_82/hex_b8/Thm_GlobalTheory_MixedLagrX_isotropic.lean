-- Prove2me | Theorems.hex_82.hex_b8.Thm_GlobalTheory_MixedLagrX_isotropic
-- name    : GlobalTheory.MixedLagrX.isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:51:29.522433+00:00
-- url     : https://prove2.me/theorems/82b8d94b-c8bf-5a4e-82da-779680c93d8f
-- title:
--   Mixed Lagr X: isotropic
-- statement:
--   The Mixed Lagr X construction uses the isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairDescendsAlongAdaptedPlane.lean#L95-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairDescendsAlongAdaptedPlane.lean#L95-L131

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
import Definitions.hex_c9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLagrangianSubspaceExists
import Definitions.hex_db.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairDescendsAlongAdaptedPlane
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
open GlobalTheory.MixedLagr GlobalTheory.MixedLagrGram
noncomputable section
open GlobalTheory GlobalTheory.MixedLagrX
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.MixedLagrX.isotropic {B : Base F E} {n n₁ d : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {W : Spc F E d} {H : Plane E n n₁}
    {j₀ j₁ : ℕ} (M : Model σ X W) (M₁ : Model σ X₁ W) (hH : H.IsAdapted σ B X X₁ j₀ j₁) (a a' : Fin d → AE F E)
    (z z' : Matrix (Fin n₁) (Fin d) (AE F E)) (hz : (M₁.co.e z).1 = 0) (hz' : (M₁.co.e z').1 = 0) :
    (M.co.e (Matrix.vecMulVec (incV F H.x) a + incM F H.ι * z)).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec (incV F H.x) a' + incM F H.ι * z')).2 =
      (M.co.e (Matrix.vecMulVec (incV F H.x) a' + incM F H.ι * z')).1 ⬝ᵥ
        (M.co.e (Matrix.vecMulVec (incV F H.x) a + incM F H.ι * z)).2 := by sorry
