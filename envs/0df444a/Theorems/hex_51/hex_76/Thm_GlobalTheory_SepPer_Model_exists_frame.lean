-- Prove2me | Theorems.hex_51.hex_76.Thm_GlobalTheory_SepPer_Model_exists_frame
-- name    : GlobalTheory.SepPer.Model.exists_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:48:48.91173+00:00
-- url     : https://prove2.me/theorems/51766403-b09d-50ea-b001-10abd7533af5
-- title:
--   Model: exists frame
-- statement:
--   The Model construction uses the exists frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/DecayAtOfPos.lean#L17-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/DecayAtOfPos.lean#L17-L74

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DecayAtOfPos
import Theorems.hex_47.hex_d0.Thm_Formalism_DivisionValues_ConjugateWeightGram_exists_frame
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_68.hex_4a.Thm_Formalism_FourierDecayAlt_P_S3x5_exists_frame
import Theorems.hex_0b.hex_72.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_exists_frame
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_exists_frame
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_cc.hex_de.Thm_GlobalTheory_AdelicU_SelfDual_exists_frame
import Theorems.hex_6d.hex_6f.Thm_GlobalTheory_DescentPairing_exists_frame
import Theorems.hex_e7.hex_b9.Thm_GlobalTheory_LatticeMinuscule_exists_frame
import Theorems.hex_b1.hex_83.Thm_GlobalTheory_PeriodOnto_exists_frame
import Theorems.hex_52.hex_32.Thm_GlobalTheory_SelfDualGenus_exists_frame
import Theorems.hex_90.hex_3b.Thm_GlobalTheory_TestLat_SlopeModel_exists_frame
import Theorems.hex_75.hex_07.Thm_GlobalTheory_VeryAmplePow_exists_frame
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.ChainFr GlobalTheory.SepRows Matrix
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.SepPer GlobalTheory.SepPer.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.SepPer.Model.exists_frame {r n : ℕ} (h : r + 1 = n) (G : Matrix (Fin n) (Fin n) ℂ) (hG : Gᴴ = G) (I : Matrix (Fin n) (Fin r) ℂ)
    (Z : Matrix (Fin n) (Fin 1) ℂ) (FA : Matrix (Fin r) (Fin r) ℂ) (hA : IsUnit FA) (εA : Fin r → Bool)
    (h1 : Iᴴ * G * I = FAᴴ * Formalism.REAL.Jm εA * FA) (h2 : Iᴴ * G * Z = 0) (h3 : Zᴴ * G * Z = 1) :
    ∃ (ε : Fin n → Bool) (FB : Matrix (Fin n) (Fin n) ℂ), IsUnit FB ∧ FBᴴ * Formalism.REAL.Jm ε * FB = G ∧
      ∀ (y : Fin r → ℂ) (a : ℂ), eu (FB *ᵥ (I *ᵥ y + a • fun i => Z i 0)) ^ 2 = eu (FA *ᵥ y) ^ 2 + ‖a‖ ^ 2 := by sorry
