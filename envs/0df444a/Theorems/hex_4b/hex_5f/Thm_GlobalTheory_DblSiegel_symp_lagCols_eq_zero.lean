-- Prove2me | Theorems.hex_4b.hex_5f.Thm_GlobalTheory_DblSiegel_symp_lagCols_eq_zero
-- name    : GlobalTheory.DblSiegel.symp_lagCols_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:15.739882+00:00
-- url     : https://prove2.me/theorems/4b5f68c6-2d00-5c01-8e31-27b35e2c62d6
-- title:
--   Dbl Siegel: symp lag Cols eq zero
-- statement:
--   The Dbl Siegel construction uses the symp lag Cols eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L52-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L52-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompatStatement
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugateStatement
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRight
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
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
open GlobalTheory GlobalTheory.DblSiegel

theorem GlobalTheory.DblSiegel.symp_lagCols_eq_zero : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n d d₁ : ℕ) (X : Spc F E n) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ),
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ (y₁ y₂ : Fin n → AE F E) (Z : Matrix (Fin n) (Fin d₁) (AE F E)),
    symp (R := AF F) (cA σ) (-1) (incM F X.J) (dbl (incM F W.J))
        (Z * (Matrix.fromRows (incM F H'.ι) (incM F H'.ι))ᵀ) (Matrix.vecMulVec y₁ (Sum.elim (incV F H'.x) 0)) = 0 ∧
      symp (R := AF F) (cA σ) (-1) (incM F X.J) (dbl (incM F W.J))
        (Z * (Matrix.fromRows (incM F H'.ι) (incM F H'.ι))ᵀ) (Matrix.vecMulVec y₂ (Sum.elim 0 (incV F H'.x))) = 0 ∧
      symp (R := AF F) (cA σ) (-1) (incM F X.J) (dbl (incM F W.J))
        (Matrix.vecMulVec y₁ (Sum.elim (incV F H'.x) 0)) (Matrix.vecMulVec y₂ (Sum.elim 0 (incV F H'.x))) = 0 := by sorry
