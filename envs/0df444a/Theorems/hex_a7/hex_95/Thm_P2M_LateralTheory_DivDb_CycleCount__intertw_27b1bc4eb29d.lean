-- Prove2me | Theorems.hex_a7.hex_95.Thm_P2M_LateralTheory_DivDb_CycleCount__intertw_27b1bc4eb29d
-- name    : P2M_LateralTheory_DivDb_CycleCount__intertw_27b1bc4eb29d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:38.152166+00:00
-- url     : https://prove2.me/theorems/a7959dff-50a7-56ea-a9d8-3518cfea0c05
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  intertw 27b1bc4eb29d: P2 M Lateral Theory Div Db Cycle Count  intertw 27b1bc4eb29d
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  intertw 27b1bc4eb29d construction uses the P2 M Lateral Theory Div Db Cycle Count  intertw 27b1bc4eb29d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L58-L62

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem P2M_LateralTheory_DivDb_CycleCount__intertw_27b1bc4eb29d {n : ℕ} (p : Fin n → Mat C N) (y : Mat C N) (π : Equiv.Perm (Fin n))
    (hπ : ∀ j, y * p j = p (π j) * y) (m : ℕ) (j : Fin n) : y ^ m * p j = p ((π ^ m) j) * y ^ m := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«intertw» := P2M_LateralTheory_DivDb_CycleCount__intertw_27b1bc4eb29d
