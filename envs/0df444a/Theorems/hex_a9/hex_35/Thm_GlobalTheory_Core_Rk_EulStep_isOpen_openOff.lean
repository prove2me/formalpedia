-- Prove2me | Theorems.hex_a9.hex_35.Thm_GlobalTheory_Core_Rk_EulStep_isOpen_openOff
-- name    : GlobalTheory.Core.Rk.EulStep.isOpen_openOff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:38:16.878338+00:00
-- url     : https://prove2.me/theorems/a9353254-50fb-5ae6-a3c7-8f8ed007a79d
-- title:
--   Eul Step: is Open open Off
-- statement:
--   The Eul Step construction uses the is Open open Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SetIntegralUnramifiedPlacesUnionEqLocalFactors.lean#L19-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SetIntegralUnramifiedPlacesUnionEqLocalFactors.lean#L19-L33

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralUnramifiedOutsideOpenSubsetInsertPlaceStatement
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeterssonCoefficientBoundedSphericalUnramifiedStatement
import Definitions.hex_5c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralUnramifiedPlacesUnionEqLocalFactors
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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.EulStep

theorem GlobalTheory.Core.Rk.EulStep.isOpen_openOff {D : D7} (A : HSp D) (L : Lat A) (hL : IsSelfDualC A L) (S : Finset (FinPl D)) :
    IsOpen (openOff A L S) := by sorry
