-- Prove2me | Theorems.hex_ae.hex_86.Thm_GlobalTheory_JSW_Cut_Block_exists_blocks_cell_cor_iff
-- name    : GlobalTheory.JSW.Cut.Block.exists_blocks_cell_cor_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:11.745558+00:00
-- url     : https://prove2.me/theorems/ae86286d-60c8-5e13-b1c3-b646358dc831
-- title:
--   Block: exists blocks cell cor iff
-- statement:
--   The Block construction uses the exists blocks cell cor iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockGroupUnipotentDoubleCosetCellBlockDia.lean#L37-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockGroupUnipotentDoubleCosetCellBlockDia.lean#L37-L61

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

theorem GlobalTheory.JSW.Cut.Block.exists_blocks_cell_cor_iff : ∀ {F : Type} [NormedField F] {m : ℕ} (U : Subgroup (GL (Fin (m + 2)) F)), IsCompact (U : Set (GL (Fin (m + 2)) F)) → IsOpen (U : Set (GL (Fin (m + 2)) F)) → ∃ B : Subgroup (GL (Fin (m + 1)) F), IsCompact (B : Set (GL (Fin (m + 1)) F)) ∧ IsOpen (B : Set (GL (Fin (m + 1)) F)) ∧ (∀ b, GlobalTheory.JSW.KirFin.cor b ∈ U → b ∈ B) ∧ ∀ h₀ h : GL (Fin (m + 1)) F, GlobalTheory.JSW.KirFin.cor h ∈ GlobalTheory.JSW.Cut.cell (GlobalTheory.JSW.KirFin.cor h₀) (U : Set (GL (Fin (m + 2)) F)) ↔ h ∈ GlobalTheory.JSW.Cut.cell h₀ (B : Set (GL (Fin (m + 1)) F)) := by sorry
