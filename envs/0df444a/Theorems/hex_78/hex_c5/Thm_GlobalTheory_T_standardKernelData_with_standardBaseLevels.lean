-- Prove2me | Theorems.hex_78.hex_c5.Thm_GlobalTheory_T_standardKernelData_with_standardBaseLevels
-- name    : GlobalTheory.T.standardKernelData_with_standardBaseLevels
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:37:32.470488+00:00
-- url     : https://prove2.me/theorems/78c5cfa3-4bbf-508b-afc3-26105f1dc8a7
-- title:
--   T: standard Kernel Data with standard Base Levels
-- statement:
--   The T construction uses the standard Kernel Data with standard Base Levels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardKernelDataWithStandardReadersStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StandardKernelDataWithStandardReadersStatement.lean#L13-L14

import Mathlib
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardKernelDataWithStandardBaseLevels
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_55.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardKernelDataWithStandardReadersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.standardKernelData_with_standardBaseLevels : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex), I.StdKer l Z t → ∃ t' : KerEntTied ex, I.StdKer l Z t' ∧ GlobalTheory.Pdv.StdRd I l Z t' ∧ t'.TopPinned := by sorry
