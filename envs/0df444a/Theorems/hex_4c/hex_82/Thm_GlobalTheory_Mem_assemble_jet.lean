-- Prove2me | Theorems.hex_4c.hex_82.Thm_GlobalTheory_Mem_assemble_jet
-- name    : GlobalTheory.Mem.assemble_jet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:53.262156+00:00
-- url     : https://prove2.me/theorems/4c8233af-945b-574b-bb94-2635c4ce4275
-- title:
--   Mem: assemble jet
-- statement:
--   The Mem construction uses the assemble jet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AssembleLattice.lean#L178-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AssembleLattice.lean#L178-L178

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
variable (B : Base) (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (N : NStage B C W)
    (G : GJStage B C)

theorem GlobalTheory.Mem.assemble_jet : (assemble B C W V S N G).jet = G.jet := by sorry
