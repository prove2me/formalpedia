-- Prove2me | Theorems.hex_6d.hex_0a.Thm_GlobalTheory_ArchRec_BasisChange_exists_equiv
-- name    : GlobalTheory.ArchRec.BasisChange.exists_equiv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:47:32.161618+00:00
-- url     : https://prove2.me/theorems/6d0ab0c4-502b-5339-8059-7d1876422e9c
-- title:
--   Basis Change: exists equiv
-- statement:
--   The Basis Change construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAdaptedBasisUnitarySubstitution.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAdaptedBasisUnitarySubstitution.lean#L52-L68

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_43.hex_ab.Thm_GlobalTheory_JointHarm_FMul_Jm_conj
import Theorems.hex_a9.hex_dc.Thm_GlobalTheory_JointHarm_FMul_Jm_mul_Jm
import Theorems.hex_e5.hex_2b.Thm_GlobalTheory_JointHarm_FMul_fockL_lsub_adj
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_JointHarm_FMul_lsub_X
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_JointHarm_FMul_lsub_mul
import Theorems.hex_9c.hex_08.Thm_GlobalTheory_JointHarm_FMul_lsub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.BasisChange
open GlobalTheory.JointHarm.FMul (lsub lsub_X lsub_one lsub_mul fockL_lsub_adj Jm_mul_Jm Jm_conj)
open scoped Kronecker ComplexOrder
variable {σ : Type}
variable [Fintype σ]
variable [DecidableEq σ]

theorem GlobalTheory.ArchRec.BasisChange.exists_equiv {M : Matrix σ σ ℂ} (h : M * Mᴴ = 1) :
    ∃ ς : MvPolynomial σ ℂ ≃ₗ[ℂ] MvPolynomial σ ℂ, Graded ς ∧ (∀ P Q, fockIp (ς P) (ς Q) = fockIp P Q) ∧
      ∀ P, ς P = lsub M P := by sorry
