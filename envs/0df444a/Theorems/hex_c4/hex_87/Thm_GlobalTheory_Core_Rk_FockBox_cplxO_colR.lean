-- Prove2me | Theorems.hex_c4.hex_87.Thm_GlobalTheory_Core_Rk_FockBox_cplxO_colR
-- name    : GlobalTheory.Core.Rk.FockBox.cplxO_colR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:36:07.402586+00:00
-- url     : https://prove2.me/theorems/c487d651-7bd3-5cdf-8e4b-b20676f1044b
-- title:
--   Fock Box: cplx O col R
-- statement:
--   The Fock Box construction uses the cplx O col R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingSeesawTensorMapPolynomialFockVector.lean#L187-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingSeesawTensorMapPolynomialFockVector.lean#L187-L196

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_cd.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunctionDoublingSeesawOfStandardCharStatement
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_84.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingSeesawTensorMapPolynomialFockVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FockBox
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (resL resR)
open GlobalTheory.OrientedHeis
variable {D : D7} {θ : InfFam D} {ψ : AddChar (AF D.host.F) ℂ}
variable {A B : HSp D}

theorem GlobalTheory.Core.Rk.FockBox.cplxO_colR (s : Matrix (Fin A.rank) (Fin A.rank) ℂ) (s' : Matrix (Fin B.rank) (Fin B.rank) ℂ)
    (z : Matrix (Fin B.rank) (Fin (dblSp A).rank) ℂ) :
    (cplxO (n := (dblSp A).rank) ((Matrix.fromBlocks s 0 0 (-s)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) s' z).submatrix
      id (colR A) = cplxO s s' (-z.submatrix id (colR A)) := by sorry
