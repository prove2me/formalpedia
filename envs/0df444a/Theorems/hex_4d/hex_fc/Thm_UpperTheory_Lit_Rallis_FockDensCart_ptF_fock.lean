-- Prove2me | Theorems.hex_4d.hex_fc.Thm_UpperTheory_Lit_Rallis_FockDensCart_ptF_fock
-- name    : UpperTheory.Lit.Rallis.FockDensCart.ptF_fock
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-09T19:33:24.463233+00:00
-- url     : https://prove2.me/theorems/4dfc2607-3cc4-5310-8819-fe4e4dbfd7c3
-- title:
--   Fock Dens Cart: pt F fock
-- statement:
--   The Fock Dens Cart construction uses the pt F fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L260-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/RallisInnerProduct/ThetaFunApproxByFockVectorsOfCartanInvolutions.lean#L260-L313

import Mathlib
import Definitions.hex_9a.hex_2c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Definitions.hex_87.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockOfVac
import Definitions.hex_5d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsONBasis
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilSectionDegeneratePrincipalSeriesLaw
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_46.hex_73.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_ThetaFunApproxByFockVectorsOfCartanInvolutions
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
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

theorem UpperTheory.Lit.Rallis.FockDensCart.ptF_fock (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ) (A : Fr S) (B : Fr T) {f : WO S T → ℂ}
    (hf : IsVacF ψ θ A B f) (P : MvPolynomial (FVar D T.rank S.rank) ℂ) :
    IsThetaFunO ψ S T (ptF ψ θ A B f P) ∧ ∀ l : List (D.what₂.Tau × Matrix (Fin T.rank) (Fin S.rank) ℂ),
      P.totalDegree < l.length →
        l.foldr (fun p g => annih (heisO ψ S T) θ p.1 (cplxO (A.cart p.1) (B.cart p.1)) p.2 g) (ptF ψ θ A B f P) = 0 := by sorry
