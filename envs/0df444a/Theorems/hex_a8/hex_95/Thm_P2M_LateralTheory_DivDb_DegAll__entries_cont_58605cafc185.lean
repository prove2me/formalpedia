-- Prove2me | Theorems.hex_a8.hex_95.Thm_P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185
-- name    : P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:49:13.083605+00:00
-- url     : https://prove2.me/theorems/a8952a71-d924-4d46-b779-1ee62ff2c837
-- title:
--   P2 M Lateral Theory Div Db Deg All  entries cont 58605cafc185: P2 M Lateral Theory Div Db Deg All  entries cont 58605cafc185
-- statement:
--   The P2 M Lateral Theory Div Db Deg All  entries cont 58605cafc185 construction uses the P2 M Lateral Theory Div Db Deg All  entries cont 58605cafc185 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/EntriesCont.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/EntriesCont.lean#L7-L10

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e7.hex_9f.Def_Development_EtaleCohomology_DivisorCycles_EntriesCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegAll₂
open LateralTheory.DivDb

theorem P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185 {Γ K : Type} [TopologicalSpace Γ] [TopologicalSpace K] {N : ℕ}
    {φ : Γ → Mat K N} (hφ : Continuous φ) :
    Continuous (fun g => fun p : Fin N × Fin N => φ g p.1 p.2) := by sorry

alias «LateralTheory».«DivDb».«DegAll₂».«entries_cont» := P2M_LateralTheory_DivDb_DegAll__entries_cont_58605cafc185
