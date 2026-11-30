-- Prove2me | Theorems.hex_6f.hex_74.Thm_P2M_LateralTheory_DivDb_EnvStab__normd_0e4840d29ff6
-- name    : P2M_LateralTheory_DivDb_EnvStab__normd_0e4840d29ff6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:43.089157+00:00
-- url     : https://prove2.me/theorems/6f741dc9-657c-4bf3-9491-6736db083b27
-- title:
--   P2 M Lateral Theory Div Db Env Stab  normd 0e4840d29ff6: P2 M Lateral Theory Div Db Env Stab  normd 0e4840d29ff6
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  normd 0e4840d29ff6 construction uses the P2 M Lateral Theory Div Db Env Stab  normd 0e4840d29ff6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L57-L72

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.EnvStab₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N : ℕ}

theorem P2M_LateralTheory_DivDb_EnvStab__normd_0e4840d29ff6 (hC : Chain) (ρ : Γ →* GL (Fin N) C) : Normd ρ (env ρ) := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«normd» := P2M_LateralTheory_DivDb_EnvStab__normd_0e4840d29ff6
