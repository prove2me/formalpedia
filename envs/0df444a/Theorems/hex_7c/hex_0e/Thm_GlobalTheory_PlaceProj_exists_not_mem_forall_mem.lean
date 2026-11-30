-- Prove2me | Theorems.hex_7c.hex_0e.Thm_GlobalTheory_PlaceProj_exists_not_mem_forall_mem
-- name    : GlobalTheory.PlaceProj.exists_not_mem_forall_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:16:02.969501+00:00
-- url     : https://prove2.me/theorems/7c0e6eaf-68e6-582a-a83c-00ae0d20103e
-- title:
--   Place Proj: exists not mem forall mem
-- statement:
--   The Place Proj construction uses the exists not mem forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L175-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsNotMemForallMem.lean#L175-L207

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj

theorem GlobalTheory.PlaceProj.exists_not_mem_forall_mem {C E ι : Type} [Field C] [AddCommGroup E] [Module C E] [FiniteDimensional C E]
    (N : ι → Module.End C E) (hc : ∀ i j, Commute (N i) (N j)) (W K : Submodule C E)
    (hW : ∀ i, ∀ v ∈ W, N i v ∈ W) (hn : ∀ i, ∀ v ∈ W, ∃ k : ℕ, (N i ^ k) v = 0) (hWK : ¬ W ≤ K) :
    ∃ v ∈ W, v ∉ K ∧ ∀ i, N i v ∈ K := by sorry
