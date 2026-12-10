-- Prove2me | Theorems.hex_c2.hex_7d.Thm_GlobalTheory_Core_Rk_ResKill_dblInt_smul_left
-- name    : GlobalTheory.Core.Rk.ResKill.dblInt_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T06:38:42.111811+00:00
-- url     : https://prove2.me/theorems/c27d84b8-dbf4-5827-8853-a08200b56cd1
-- title:
--   Res Kill: dbl Int smul left
-- statement:
--   The Res Kill construction uses the dbl Int smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingWittTowerReduction.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingWittTowerReduction.lean#L29-L33

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_13.hex_27.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SphericalSectionOfMemCompact
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDoubledGroupSelfDualLattice
import Definitions.hex_df.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKillingImpliesVanishingStatement
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKillWittDecompositionStatement
import Definitions.hex_9a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MajorantExistsAndWittDecompositionStatement
import Definitions.hex_b6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicIwasawaDecompositionWittIsotropicStabilizeStatement
import Definitions.hex_08.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaMajorantAverageIdentityStatement
import Definitions.hex_b1.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingWittTowerReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ResKill

theorem GlobalTheory.Core.Rk.ResKill.dblInt_smul_left {D : D7} {V : HSp D} {μ : (AE D)ˣ →* Circle} {m : Measure (GA D V)} (c : ℂ)
    (E : GA D (dblSp V) → ℂ) (f : GA D V → ℂ) :
    GlobalTheory.Eis.dblInt V μ m (c • E) f f = c * GlobalTheory.Eis.dblInt V μ m E f f := by sorry
