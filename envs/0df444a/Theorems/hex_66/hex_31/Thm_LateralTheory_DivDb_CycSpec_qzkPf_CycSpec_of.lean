-- Prove2me | Theorems.hex_66.hex_31.Thm_LateralTheory_DivDb_CycSpec_qzkPf_CycSpec_of
-- name    : LateralTheory.DivDb.CycSpec_qzkPf.CycSpec_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:51:55.888751+00:00
-- url     : https://prove2.me/theorems/6631137a-f735-5ddb-bede-de11b15f0b88
-- title:
--   Cyc Spec qzk Pf: Cyc Spec of
-- statement:
--   The Cyc Spec qzk Pf construction uses the Cyc Spec of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycSpecQzkPf.lean#L96-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycSpecQzkPf.lean#L96-L165

import Definitions.hex_9e.hex_e4.Def_Development_EtaleCohomology_DivisorCycles_CycleCountPf
import Definitions.hex_6e.hex_50.Def_Development_EtaleCohomology_DivisorCycles_CycSpecQzkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycSpec_qzkPf
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.CycSpec_qzkPf.CycSpec_of : LateralTheory.DivDb.CycleCountPf.CycSpec := by sorry
