-- Prove2me | Theorems.hex_c9.hex_77.Thm_GlobalTheory_JSW_Cut_Red_mul_mem_cell_iff
-- name    : GlobalTheory.JSW.Cut.Red.mul_mem_cell_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:38.93906+00:00
-- url     : https://prove2.me/theorems/c977f66d-0ca3-5866-8ee3-21e9a23f3bc8
-- title:
--   Red: mul mem cell iff
-- statement:
--   The Red construction uses the mul mem cell iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCutoffsOfRestrictionCutoffs.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCutoffsOfRestrictionCutoffs.lean#L18-L27

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockGroupUnipotentDoubleCosetCellBlockDiaStatement
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnionStatement
import Definitions.hex_64.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCutoffsOfRestrictionCutoffs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.Cut
open GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]
open GlobalTheory.JSW.Cut.Red

theorem GlobalTheory.JSW.Cut.Red.mul_mem_cell_iff {n : ℕ} {z : GL (Fin n) F} {U : Set (GL (Fin n) F)} {u : GL (Fin n) F}
    (hu : u ∈ unipB F (Fin n)) (g : GL (Fin n) F) : u * g ∈ cell z U ↔ g ∈ cell z U := by sorry
