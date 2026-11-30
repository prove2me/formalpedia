-- Prove2me | Theorems.hex_b0.hex_16.Thm_P2M_LateralTheory_DivDb_AlgStruct__expand_dcafc1848653
-- name    : P2M_LateralTheory_DivDb_AlgStruct__expand_dcafc1848653
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:49:27.650674+00:00
-- url     : https://prove2.me/theorems/b016b892-e8da-507b-831b-80574ccb4ff1
-- title:
--   P2 M Lateral Theory Div Db Alg Struct  expand dcafc1848653: P2 M Lateral Theory Div Db Alg Struct  expand dcafc1848653
-- statement:
--   The P2 M Lateral Theory Div Db Alg Struct  expand dcafc1848653 construction uses the P2 M Lateral Theory Div Db Alg Struct  expand dcafc1848653 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/AlgStruct2.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/AlgStruct2.lean#L29-L33

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_e8.hex_1b.Def_Development_EtaleCohomology_DivisorCycles_AlgStruct2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb
open LateralTheory.DivDb.AlgStruct₂
variable {C : Type} [Field C] {N n : ℕ} {p : Fin n → Mat C N}

theorem P2M_LateralTheory_DivDb_AlgStruct__expand_dcafc1848653 (hp : Sys p) (Y : Mat C N) : Y = ∑ i, ∑ j, p i * Y * p j := by sorry

alias «LateralTheory».«DivDb».«AlgStruct₂».«expand» := P2M_LateralTheory_DivDb_AlgStruct__expand_dcafc1848653
