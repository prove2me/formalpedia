-- Prove2me | Theorems.hex_76.hex_9d.Thm_UpperTheory_ratIdeleAbs_realIdele_natIdele_unitIdeles
-- name    : UpperTheory.ratIdeleAbs_realIdele_natIdele_unitIdeles
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:20:01.775814+00:00
-- url     : https://prove2.me/theorems/769da24b-8347-5086-8920-1e4cd782940a
-- title:
--   Upper Theory: rat Idele Abs real Idele nat Idele unit Ideles
-- statement:
--   The Upper Theory construction uses the rat Idele Abs real Idele nat Idele unit Ideles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/RatIdeleAbsRealIdeleNatIdeleUnitIdeles.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/RatIdeleAbsRealIdeleNatIdeleUnitIdeles.lean#L152-L160

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharpolySmulMap
import Definitions.hex_91.hex_11.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IdeleModuleInfIdDetLe
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_RatIdeleAbsRealIdeleNatIdeleUnitIdeles
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_3d.hex_ff.Thm_Formalism_L2_DIV_DivisionPackageKernel_pin
import Theorems.hex_7f.hex_29.Thm_Formalism_L2_DIV_EvTie3_pin
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.ratIdeleAbs_realIdele_natIdele_unitIdeles :
    (∀ r : ℝ, r ≠ 0 → ab (iy r) = |r|) ∧ (∀ n : ℕ, 0 < n → ab (pin n) = (n : ℝ)⁻¹) ∧ (∀ t ∈ UU, ab t = 1) ∧
        (∀ (r : ℝ) (n : ℕ), r ≠ 0 → 0 < n → re ((iy r * pin n : (A ℚ)ˣ) : A ℚ) = r) := by sorry
