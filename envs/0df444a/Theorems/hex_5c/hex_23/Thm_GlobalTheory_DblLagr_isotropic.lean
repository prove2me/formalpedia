-- Prove2me | Theorems.hex_5c.hex_23.Thm_GlobalTheory_DblLagr_isotropic
-- name    : GlobalTheory.DblLagr.isotropic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:55:19.836852+00:00
-- url     : https://prove2.me/theorems/5c232e3d-535d-5ea5-9245-07d4ca582661
-- title:
--   Dbl Lagr: isotropic
-- statement:
--   The Dbl Lagr construction uses the isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedW.lean#L132-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedW.lean#L132-L167

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_db.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulTransposeInjective
import Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticIsotropicPlaneVanishesAdelic
import Definitions.hex_b8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormRestrictedPlane
import Definitions.hex_51.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewDeterminantNeZeroFirstSpace
import Definitions.hex_03.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedW
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_MixedLagrGram_hTens_eq_trace
import Theorems.hex_80.hex_27.Thm_GlobalTheory_MixedLagrGram_incM_map_cA
import Theorems.hex_95.hex_e2.Thm_GlobalTheory_MixedLagr_hTens_vecMulVec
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
open GlobalTheory GlobalTheory.DblLagr
open GlobalTheory.MixedLagr (hat hat_add hat_smul hTens_vecMulVec)
open GlobalTheory.MixedLagrGram (hTens_eq_trace incM_map_cA)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblLagr.isotropic {σ : E →ₐ[F] E} {B : Base F E} {d d₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E d₁} {H' : Plane E d d₁} {i₀ i₁ : ℕ}
    (hH : H'.IsAdapted σ B W W₁ i₀ i₁) {β κ κ₁ : Type} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype κ₁]
    (JB : Matrix β β (AE F E)) (dd : Darboux (symp (cA σ) (-1) (incM F W.J) JB) κ)
    (dd₁ : Darboux (symp (cA σ) (-1) (incM F W₁.J) JB) κ₁) (y y' : β → AE F E) (z z' : Matrix (Fin d₁) β (AE F E))
    (hz : (dd₁.e z).1 = 0) (hz' : (dd₁.e z').1 = 0) :
    (dd.e (Matrix.vecMulVec (incV F H'.x) y + incM F H'.ι * z)).1 ⬝ᵥ
        (dd.e (Matrix.vecMulVec (incV F H'.x) y' + incM F H'.ι * z')).2 =
      (dd.e (Matrix.vecMulVec (incV F H'.x) y' + incM F H'.ι * z')).1 ⬝ᵥ
        (dd.e (Matrix.vecMulVec (incV F H'.x) y + incM F H'.ι * z)).2 := by sorry
