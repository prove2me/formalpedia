-- Prove2me | Theorems.hex_c0.hex_60.Thm_P2M_GlobalTheory_Mem_assemble_u__7d9f91e60253
-- name    : P2M_GlobalTheory_Mem_assemble_u__7d9f91e60253
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:20.678434+00:00
-- url     : https://prove2.me/theorems/c0604f44-2bde-538e-a2c2-2d4f9658d21a
-- title:
--   P2 M Global Theory Mem assemble u  7d9f91e60253: P2 M Global Theory Mem assemble u  7d9f91e60253
-- statement:
--   The P2 M Global Theory Mem assemble u  7d9f91e60253 construction uses the P2 M Global Theory Mem assemble u  7d9f91e60253 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AssembleLattice.lean#L169-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AssembleLattice.lean#L169-L169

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

theorem P2M_GlobalTheory_Mem_assemble_u__7d9f91e60253 : (assemble B C W V S N G).u₀ = B.u₀ := by sorry

alias «GlobalTheory».«Mem».«assemble_u₀» := P2M_GlobalTheory_Mem_assemble_u__7d9f91e60253
