-- Prove2me | Theorems.hex_ce.hex_8a.Thm_GlobalTheory_ArchRec_DerFock_omDir_cplx
-- name    : GlobalTheory.ArchRec.DerFock.omDir_cplx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:27:01.279731+00:00
-- url     : https://prove2.me/theorems/ce8ab4b9-084c-51f5-88d1-9794ccf27942
-- title:
--   Der Fock: om Dir cplx
-- statement:
--   The Der Fock construction uses the om Dir cplx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFockPolynomialOperatorHeisenbergDerivative.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsFockPolynomialOperatorHeisenbergDerivative.lean#L152-L160

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_b0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialOperatorHeisenbergDerivative
import Theorems.hex_8d.hex_b1.Thm_GlobalTheory_FockIndep_omDir_cplx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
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
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.DerFock
open Complex GlobalTheory.FockIndep GlobalTheory.OrientedHeis
open scoped Real
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
variable {τ : D.what₂.Tau} {sS : Mn S.rank} {sT : Mn T.rank}
  (hS : IsCartanInv (gramAt D S τ) sS) (hT : IsCartanInv (gramAt D T τ) sT) (z z' : Matrix (Fin T.rank) (Fin S.rank) ℂ)
include hS hT

theorem GlobalTheory.ArchRec.DerFock.omDir_cplx :
    omDir S T τ (cplxO sS sT z) τ (cplxO sS sT z') = omDir S T τ z τ z' ∧
    omDir S T τ z τ (cplxO sS sT z') = -omDir S T τ (cplxO sS sT z) τ z' := by sorry
