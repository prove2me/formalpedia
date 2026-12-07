-- Prove2me | Theorems.hex_92.hex_32.Thm_GlobalTheory_FockLieQuad_fockP_X_mul
-- name    : GlobalTheory.FockLieQuad.fockP_X_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:36:26.143743+00:00
-- url     : https://prove2.me/theorems/9232e840-f968-5cf0-b381-275a629d99bf
-- title:
--   Fock Lie Quad: fock P X mul
-- statement:
--   The Fock Lie Quad construction uses the fock P X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L126-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L126-L146

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FockLieQuad
open Complex MvPolynomial
open scoped ComplexConjugate
variable {D : D7} {m n pS pT : ℕ} {YS : Matrix (Fin n) (Fin n) ℂ} {YT : Matrix (Fin m) (Fin m) ℂ} {τ : D.what₂.Tau}
open Classical

theorem GlobalTheory.FockLieQuad.fockP_X_mul (hS : IsPMat pS YS) (hT : IsPMat pT YT) (y : FVar D m n) (P : MvPolynomial (FVar D m n) ℂ) :
    fockP τ pS pT YS YT (X y * P) = X y * fockP τ pS pT YS YT P - if y.1 = τ then
      ∑ i, ∑ d, conj (lin pS pT (act YS YT (single y.2.1 y.2.2 1)) i d) • pderiv (τ, i, d) P else 0 := by sorry
