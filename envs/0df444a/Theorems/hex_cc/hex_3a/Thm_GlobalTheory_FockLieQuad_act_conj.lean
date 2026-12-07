-- Prove2me | Theorems.hex_cc.hex_3a.Thm_GlobalTheory_FockLieQuad_act_conj
-- name    : GlobalTheory.FockLieQuad.act_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:42.951204+00:00
-- url     : https://prove2.me/theorems/cc3ae11e-ffdd-58a4-8d3e-c6bf27ee33fe
-- title:
--   Fock Lie Quad: act conj
-- statement:
--   The Fock Lie Quad construction uses the act conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L412-L417
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockOperatorActsByNoncompactQuadraticOps.lean#L412-L417

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_44.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PureTensorOInjective
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_be.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitianStatement
import Definitions.hex_3a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergMatrixCoeffRealLineSkewStatement
import Definitions.hex_d9.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOperatorActsByNoncompactQuadraticOps
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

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
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis

theorem GlobalTheory.FockLieQuad.act_conj {m n : ℕ} {B : Matrix (Fin n) (Fin n) ℂ} {B' : Matrix (Fin m) (Fin m) ℂ} (h : IsUnit B.det)
    (h' : IsUnit B'.det) (YS : Matrix (Fin n) (Fin n) ℂ) (YT : Matrix (Fin m) (Fin m) ℂ)
    (N : Matrix (Fin m) (Fin n) ℂ) :
    B' * YT * B'⁻¹ * (B' * N * B⁻¹) - B' * N * B⁻¹ * (B * YS * B⁻¹) = B' * act YS YT N * B⁻¹ := by sorry
