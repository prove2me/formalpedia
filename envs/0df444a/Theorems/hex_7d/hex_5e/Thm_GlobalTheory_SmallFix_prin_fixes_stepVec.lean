-- Prove2me | Theorems.hex_7d.hex_5e.Thm_GlobalTheory_SmallFix_prin_fixes_stepVec
-- name    : GlobalTheory.SmallFix.prin_fixes_stepVec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:25:04.935072+00:00
-- url     : https://prove2.me/theorems/7d5e6976-3ef4-5ed0-8edb-e85e74016f80
-- title:
--   Small Fix: prin fixes step Vec
-- statement:
--   The Small Fix construction uses the prin fixes step Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PrincipalCongruenceFixesDefiniteStepVector.lean#L151-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PrincipalCongruenceFixesDefiniteStepVector.lean#L151-L184

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_75.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumFixesVacuumNonSplitPlaceUnramified
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilOperatorLatticeStabiliserFixesVacuumNonsplit
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_9d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OmegaQEmpty
import Definitions.hex_6b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmulStatement
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsThetaStatement
import Definitions.hex_33.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMemStatement
import Definitions.hex_6c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductionsStatement
import Definitions.hex_2a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPlacesDatumMulRightSourceLevelStatement
import Definitions.hex_56.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GlobalFormOfSiegelWeil
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_c1.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrincipalCongruenceFixesDefiniteStepVector
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmallFix
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
set_option maxHeartbeats 1000000
open Classical

theorem GlobalTheory.SmallFix.prin_fixes_stepVec : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (A H : HSp D) (χA : (AE D)ˣ →* Circle) (om : WRep A H) (sA : RealMat A) (sH : RealMat H), IsInfFam θ → (∃ η, GlobalTheory.WeilParts.IsEtaTilde D η) → IsWeilDatumO ψ A H χA 1 om → (∀ τ, IsCartanInv (gramAt D A τ) (sA τ)) → (∀ τ, IsCartanInv (gramAt D H τ) (sH τ)) → A.rank ≤ H.rank → ∀ (β : GL (Fin A.rank) (Formalism.IndefR.Lev.EAf D)) (Z : Finset (Formalism.L2.DIV.Pl D.host.E)), Places A β Z → ∀ (βH : GL (Fin H.rank) (Formalism.IndefR.Lev.EAf D)) (f₀ f : WO A H → ℂ), Formalism.L2.DIV.IsFrame βH (frameLat H) → IsStepVecOf ψ θ A H sA sH (frameLat A) (frameLat H) β βH (prinDat A Z) (fun _ => 1) ∅ (fun _ => 1) f₀ f → IsThetaFunO ψ A H f → ∀ κ ∈ prin A β Z, om (κ, 1) f = f := by sorry
