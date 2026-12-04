-- Prove2me | Theorems.hex_d8.hex_7b.Thm_GlobalTheory_JSW_Cut_Block_mir_left_inj
-- name    : GlobalTheory.JSW.Cut.Block.mir_left_inj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:08.903692+00:00
-- url     : https://prove2.me/theorems/d87b0f41-a433-5dd4-9588-01119f21f79f
-- title:
--   Block: mir left inj
-- statement:
--   The Block construction uses the mir left inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockGroupUnipotentDoubleCosetCellBlockDia.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockGroupUnipotentDoubleCosetCellBlockDia.lean#L22-L25

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_a7.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockGroupUnipotentDoubleCosetCellBlockDia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut GlobalTheory.JSW.Cut.Block
open GlobalTheory.JSW.KirFin GlobalTheory.SmGL
variable {F : Type} [NormedField F] {m : ℕ}

theorem GlobalTheory.JSW.Cut.Block.mir_left_inj {g h : GL (Fin m) F} {x y : Fin m → F} (e : mir g x = mir h y) : g = h := by sorry
