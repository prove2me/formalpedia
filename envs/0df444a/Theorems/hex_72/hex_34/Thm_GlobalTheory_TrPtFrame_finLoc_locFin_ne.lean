-- Prove2me | Theorems.hex_72.hex_34.Thm_GlobalTheory_TrPtFrame_finLoc_locFin_ne
-- name    : GlobalTheory.TrPtFrame.finLoc_locFin_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:15:25.216797+00:00
-- url     : https://prove2.me/theorems/72343db3-69b8-5f79-ae3e-a31c33908ad8
-- title:
--   Tr Pt Frame: fin Loc loc Fin ne
-- statement:
--   The Tr Pt Frame construction uses the fin Loc loc Fin ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSplitFramePrincipalLevelFiniteGroup.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSplitFramePrincipalLevelFiniteGroup.lean#L26-L30

import Mathlib
import Definitions.hex_e4.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RadicalNoFixedVectors
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_da.hex_d8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenCuspidalIff_7e75138a724f7143
import Definitions.hex_5b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPointCarryingFrameLat
import Definitions.hex_f0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIrreducibleAdmissibleLocalComponentFiniteA
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_5b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsConjPlOfUnderEqOfNe
import Definitions.hex_de.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedFnConjLocFinEqOne
import Definitions.hex_da.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFrameInvMul
import Definitions.hex_50.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSplitFramePrincipalLevelFiniteGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.TrPtFrame

theorem GlobalTheory.TrPtFrame.finLoc_locFin_ne {D : D7} (V : HSp D) {u v : HeightOneSpectrum (𝓞 D.host.F)} (h : u ≠ v) (x : Gv V v) :
    finLoc V u (locFin V v x) = 1 := by sorry
