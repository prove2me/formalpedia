-- Prove2me | Theorems.hex_5e.hex_af.Thm_UpperTheory_ConvolutionTheory_BW_exists_sys
-- name    : UpperTheory.ConvolutionTheory.BW.exists_sys
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T03:02:57.45372+00:00
-- url     : https://prove2.me/theorems/5eafc2cf-3289-50ac-97a2-cc8eda2f7151
-- title:
--   BW: exists sys
-- statement:
--   The BW construction uses the exists sys property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CommuteCenterRtInfGL.lean#L176-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CommuteCenterRtInfGL.lean#L176-L289

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_6e.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_ZSpec
import Definitions.hex_e3.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_HkApply
import Definitions.hex_98.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_BandOps
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_DatBasics
import Definitions.hex_47.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompBound
import Definitions.hex_43.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompShift
import Definitions.hex_8c.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompCap
import Definitions.hex_71.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_CompHecke
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_62.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CommuteCenterRtInfGL
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_01.hex_84.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_aeval
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_a1.hex_aa.Thm_UpperTheory_ConvolutionTheory_BW_Umg_hk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep PositivityTheory.Rg.Fx UpperTheory.V.Cm GroundTheory.Automorphic
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ} {S : Set (Pl E)}

theorem UpperTheory.ConvolutionTheory.BW.exists_sys (d : Dat S n) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : Module A (bsp S n hC)) (_ : IsScalarTower ℂ A (bsp S n hC))
      (Z : (E →+* ℂ) × Fin n → A) (H : Pl E × Fin n → A) (I : Fin d.len → A) (t : Multiplicative (Fin d.len → ℝ) →* A),
      (∀ (P : MvPolynomial ((E →+* ℂ) × Fin n) ℂ) (v : bsp S n hC),
        ((MvPolynomial.aeval Z P • v : bsp S n hC) : Sm E n) = zop P v) ∧
      (∀ k : Pl E × Fin n, k.1 ∉ S → ∀ v : bsp S n hC, ((H k • v : bsp S n hC) : Sm E n) = hk n k.1 (k.2 + 1) v) ∧
      AbsSys Z H I t (cmp d hC) d.idx d.lamR d.hEP {k | k.1 ∉ S} C := by sorry
