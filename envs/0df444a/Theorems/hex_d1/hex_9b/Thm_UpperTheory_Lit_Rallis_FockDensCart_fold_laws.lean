-- Prove2me | Theorems.hex_d1.hex_9b.Thm_UpperTheory_Lit_Rallis_FockDensCart_fold_laws
-- name    : UpperTheory.Lit.Rallis.FockDensCart.fold_laws
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:34:33.469972+00:00
-- url     : https://prove2.me/theorems/d19b67d6-d144-576e-82d0-8b369a1139dd
-- title:
--   Fock Dens Cart: fold laws
-- statement:
--   The Fock Dens Cart construction uses the fold laws property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L323-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L323-L342

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Rallis UpperTheory.Lit.Rallis.FockDensCart
open GlobalTheory
open GlobalTheory.FockIndep GlobalTheory.OrientedHeis GlobalTheory.ChainFr
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}

theorem UpperTheory.Lit.Rallis.FockDensCart.fold_laws (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (sS : RealMat S) (sT : RealMat T)
    (l : List (D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ)) :
    (∀ g, IsThetaFunO ψ S T g →
      IsThetaFunO ψ S T (l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 g) g)) ∧
    (∀ g g', IsThetaFunO ψ S T g → IsThetaFunO ψ S T g' →
      l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 g) (g + g') =
        l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 g) g +
          l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 g) g') ∧
    (∀ (a : ℂ) g, IsThetaFunO ψ S T g →
      l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 g) (a • g) =
        a • l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (sS p.1) (sT p.1)) p.2 g) g) := by sorry
