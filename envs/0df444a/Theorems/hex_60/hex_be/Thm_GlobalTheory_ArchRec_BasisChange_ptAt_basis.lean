-- Prove2me | Theorems.hex_60.hex_be.Thm_GlobalTheory_ArchRec_BasisChange_ptAt_basis
-- name    : GlobalTheory.ArchRec.BasisChange.ptAt_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:47:48.864124+00:00
-- url     : https://prove2.me/theorems/60beabc6-0e60-5cad-a949-192cf3e42161
-- title:
--   Basis Change: pt At basis
-- statement:
--   The Basis Change construction uses the pt At basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAdaptedBasisUnitarySubstitution.lean#L362-L490
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsAdaptedBasisUnitarySubstitution.lean#L362-L490

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_29.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsAdaptedBasisUnitarySubstitution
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

theorem GlobalTheory.ArchRec.BasisChange.ptAt_basis : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (τ : D.what₂.Tau), IsStdChar D ψ (-1) → IsInfFam θ → ∀ (sS frS : Mn S.rank) (εS : Fin S.rank → Bool) (sT frT : Mn T.rank) (εT : Fin T.rank → Bool), IsFrameOf (gramAt D S τ) sS εS frS → IsFrameOf (gramAt D T τ) sT εT frT → ∀ BS BT, IsAdapted (gramAt D S τ) sS BS → IsAdapted (gramAt D T τ) sT BT → ∃ ς : LPol T.rank S.rank ≃ₗ[ℂ] LPol T.rank S.rank, Graded ς ∧ (∀ P Q, fockIp (ς P) (ς Q) = fockIp P Q) ∧ ∀ f, IsThetaFunO ψ S T f → ∀ P, ptAt ψ θ S T τ sS sT BS BT f P = ptAt ψ θ S T τ sS sT frS⁻¹ frT⁻¹ f (ς P) := by sorry
