-- Prove2me | Theorems.hex_90.hex_40.Thm_P2M_LateralTheory_DivDb_CycleCount__mem_fixSp_a561da9cd37e
-- name    : P2M_LateralTheory_DivDb_CycleCount__mem_fixSp_a561da9cd37e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:36.565828+00:00
-- url     : https://prove2.me/theorems/90404ea8-4040-54bc-b39b-d2b8f1f90975
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  mem fix Sp a561da9cd37e: P2 M Lateral Theory Div Db Cycle Count  mem fix Sp a561da9cd37e
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  mem fix Sp a561da9cd37e construction uses the P2 M Lateral Theory Div Db Cycle Count  mem fix Sp a561da9cd37e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L22-L22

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

theorem P2M_LateralTheory_DivDb_CycleCount__mem_fixSp_a561da9cd37e {P : Mat C N} {u : Fin N → C} : u ∈ fixSp P ↔ P *ᵥ u = u := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«mem_fixSp» := P2M_LateralTheory_DivDb_CycleCount__mem_fixSp_a561da9cd37e
