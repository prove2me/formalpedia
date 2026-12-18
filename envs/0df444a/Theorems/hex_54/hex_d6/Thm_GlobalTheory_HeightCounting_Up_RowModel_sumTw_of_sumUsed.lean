-- Prove2me | Theorems.hex_54.hex_d6.Thm_GlobalTheory_HeightCounting_Up_RowModel_sumTw_of_sumUsed
-- name    : GlobalTheory.HeightCounting.Up.RowModel.sumTw_of_sumUsed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:31:45.993826+00:00
-- url     : https://prove2.me/theorems/54d6c8e5-f381-5a26-8681-213cb2931e33
-- title:
--   Row Model: sum Tw of sum Used
-- statement:
--   The Row Model construction uses the sum Tw of sum Used property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/InfinitesimalCharacterReference.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/InfinitesimalCharacterReference.lean#L42-L43

import Mathlib
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_ab.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DirectSumCancelRight
import Definitions.hex_82.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousNormFin
import Definitions.hex_74.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_InfinitesimalCharacterReference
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
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.RowModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting
  GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.IndefiniteRowSideFullHecke.CMTypeEmbeddings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem GlobalTheory.HeightCounting.Up.RowModel.sumTw_of_sumUsed {D : D7} {M : MtFam D} (h : SumUsed D M) : SumTw D M := by sorry
