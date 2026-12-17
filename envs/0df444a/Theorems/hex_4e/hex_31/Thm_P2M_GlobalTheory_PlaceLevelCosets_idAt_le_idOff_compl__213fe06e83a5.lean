-- Prove2me | Theorems.hex_4e.hex_31.Thm_P2M_GlobalTheory_PlaceLevelCosets_idAt_le_idOff_compl__213fe06e83a5
-- name    : P2M_GlobalTheory_PlaceLevelCosets_idAt_le_idOff_compl__213fe06e83a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:27:11.757939+00:00
-- url     : https://prove2.me/theorems/4e31500d-5eee-59be-8acb-09595544c2e6
-- title:
--   P2 M Global Theory Place Level Cosets id At le id Off compl  213fe06e83a5: P2 M Global Theory Place Level Cosets id At le id Off compl  213fe06e83a5
-- statement:
--   The P2 M Global Theory Place Level Cosets id At le id Off compl  213fe06e83a5 construction uses the P2 M Global Theory Place Level Cosets id At le id Off compl  213fe06e83a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthCongruenceSubgroupCompactOpenPlacesToAdeles.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DepthCongruenceSubgroupCompactOpenPlacesToAdeles.lean#L95-L98

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForall
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCompactOpenLatticeStabilizerAtPlaces
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_69.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasColOfChoice
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_4a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalLatticeEqIffIdempotentComponentsOver
import Definitions.hex_91.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitFrameGLFiniteMatrixOffPlaceEqOne
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_34.hex_42.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_NonemptyOffDatOfTrueD
import Definitions.hex_14.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeReductionEqOneOfCompletionCongruence
import Definitions.hex_a9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthCongruenceSubgroupCompactOpenPlacesToAdeles
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.PlaceLevelCosets
variable {D : D7}

theorem P2M_GlobalTheory_PlaceLevelCosets_idAt_le_idOff_compl__213fe06e83a5 (P : GlobalTheory.FinPl.Pl D → Prop) : idAt D P ≤ idOff D (fun v => ¬ P v) := by sorry

alias «GlobalTheory».«PlaceLevelCosets».«idAt_le_idOff_compl'» := P2M_GlobalTheory_PlaceLevelCosets_idAt_le_idOff_compl__213fe06e83a5
