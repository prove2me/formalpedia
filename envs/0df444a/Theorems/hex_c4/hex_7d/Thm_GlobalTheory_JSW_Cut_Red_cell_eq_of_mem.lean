-- Prove2me | Theorems.hex_c4.hex_7d.Thm_GlobalTheory_JSW_Cut_Red_cell_eq_of_mem
-- name    : GlobalTheory.JSW.Cut.Red.cell_eq_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:09:29.073744+00:00
-- url     : https://prove2.me/theorems/c47d8f9d-5507-52ff-ad5a-6ee47bc0f6a3
-- title:
--   Red: cell eq of mem
-- statement:
--   The Red construction uses the cell eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCutoffsOfRestrictionCutoffs.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MirabolicCutoffsOfRestrictionCutoffs.lean#L29-L38

import Mathlib
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_a1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockGroupUnipotentDoubleCosetCellBlockDiaStatement
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentDoubleCosetCellFiniteDisjointIUnionStatement
import Definitions.hex_64.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCutoffsOfRestrictionCutoffs
import Theorems.hex_a1.hex_be.Thm_GlobalTheory_JSW_Cut_cell_eq_of_mem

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

theorem GlobalTheory.JSW.Cut.Red.cell_eq_of_mem {n : ℕ} {z g : GL (Fin n) F} {U : Subgroup (GL (Fin n) F)}
    (hg : g ∈ cell z (U : Set (GL (Fin n) F))) : cell g (U : Set (GL (Fin n) F)) = cell z U := by sorry
