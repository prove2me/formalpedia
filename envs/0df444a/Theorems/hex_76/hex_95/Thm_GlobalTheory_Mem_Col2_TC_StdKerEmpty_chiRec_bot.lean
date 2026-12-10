-- Prove2me | Theorems.hex_76.hex_95.Thm_GlobalTheory_Mem_Col2_TC_StdKerEmpty_chiRec_bot
-- name    : GlobalTheory.Mem.Col2.TC.StdKerEmpty.chiRec_bot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:24:16.842663+00:00
-- url     : https://prove2.me/theorems/7695efe8-0273-5da2-b6a9-0b04ac856d8b
-- title:
--   Std Ker Empty: chi Rec bot
-- statement:
--   The Std Ker Empty construction uses the chi Rec bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetIdStdBot.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetIdStdBot.lean#L68-L71

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_9d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetIdStdBot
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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
open GlobalTheory.Mem.Col2.TC.StdKerEmpty

theorem GlobalTheory.Mem.Col2.TC.StdKerEmpty.chiRec_bot (D : D7) (idl : D.Dt ⧸ D.UO → TaylorLogMetric.IdE D) (h : TaylorLogMetric.RelDetPinned D idl) : TaylorLogMetric.chiRec D idl ⊥ = 0 := by sorry
