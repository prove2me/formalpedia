-- Prove2me | Theorems.hex_9b.hex_19.Thm_P2M_GlobalTheory_Core_Rk_ThetaGrowthBoth_thetaKO_modGrowth__cff9b038ebc9
-- name    : P2M_GlobalTheory_Core_Rk_ThetaGrowthBoth_thetaKO_modGrowth__cff9b038ebc9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:42:56.874239+00:00
-- url     : https://prove2.me/theorems/9b19d3c9-9c8b-5ae0-a223-4b331bb0a7ae
-- title:
--   P2 M Global Theory Core Rk Theta Growth Both theta KO mod Growth  cff9b038ebc9: P2 M Global Theory Core Rk Theta Growth Both theta KO mod Growth  cff9b038ebc9
-- statement:
--   The P2 M Global Theory Core Rk Theta Growth Both theta KO mod Growth  cff9b038ebc9 construction uses the P2 M Global Theory Core Rk Theta Growth Both theta KO mod Growth  cff9b038ebc9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelModerateGrowthBothVariables.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaKernelModerateGrowthBothVariables.lean#L18-L25

import Mathlib
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMulConjCuspFormIntegrableOn
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_56.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelModerateGrowthBothVariables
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
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
noncomputable section
open GlobalTheory.Size
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.ThetaGrowthBoth

theorem P2M_GlobalTheory_Core_Rk_ThetaGrowthBoth_thetaKO_modGrowth__cff9b038ebc9 : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle) (om : WRep S T), IsWeilDatumO ψ S T χS χT om → ∀ f, IsThetaFunO ψ S T f → GlobalTheory.Grow.ModGrowth₂ S T fun g h => thetaKO om g h f := by sorry

alias «GlobalTheory».«Core».«Rk».«ThetaGrowthBoth».«thetaKO_modGrowth₂» := P2M_GlobalTheory_Core_Rk_ThetaGrowthBoth_thetaKO_modGrowth__cff9b038ebc9
