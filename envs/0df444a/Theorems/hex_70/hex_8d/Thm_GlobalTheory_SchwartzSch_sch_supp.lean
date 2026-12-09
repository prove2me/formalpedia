-- Prove2me | Theorems.hex_70.hex_8d.Thm_GlobalTheory_SchwartzSch_sch_supp
-- name    : GlobalTheory.SchwartzSch.sch_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:36:25.831229+00:00
-- url     : https://prove2.me/theorems/708d62ed-c67a-5dee-a872-5c16ff316cc9
-- title:
--   Schwartz Sch: sch supp
-- statement:
--   The Schwartz Sch construction uses the sch supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatDoubledPairSchrodingerFunction.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSchwartzBruhatDoubledPairSchrodingerFunction.lean#L62-L76

import Mathlib
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_33.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinateDecayRealEntries
import Definitions.hex_13.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedModelSourceSupportFiniteComponentInBox
import Definitions.hex_61.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceMode
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergSupSobolevSeminormThetaLaws
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledPairSchrodingerFunctionContinuousIntegrabStatement
import Definitions.hex_3d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DerivativeClosedFunctionClassSmoothAndSchwartzStatement
import Definitions.hex_66.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerFunctionHasDerivAtRealLineDoubledPaiStatement
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicMatrixRealSizeBoundsAlongRealParametrisatiStatement
import Definitions.hex_80.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatDoubledPairSchrodingerFunction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.SchwartzSch
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {A B : HSp D} {ν : Measure (WO A B)}
  {𝓨 : Set (WO A B)} (hν : IsCovolOne (ratL B A) ν 𝓨) {f : WO (dblSp A) B → ℂ} (hf : IsThetaFunO ψ (dblSp A) B f)
include hψ hν hf

theorem GlobalTheory.SchwartzSch.sch_supp : ∃ K : Set (Matrix (Fin B.rank) (Fin A.rank) (Af D.host.F ⊗[D.host.F] D.host.E)), IsCompact K ∧
    ∀ x, sch ψ A B ν 𝓨 f x ≠ 0 → x.map (finPart D) ∈ K := by sorry
