-- Prove2me | Theorems.hex_4b.hex_31.Thm_P2M_LateralTheory_DivDb_BigCorner__rinv_94578a53cece
-- name    : P2M_LateralTheory_DivDb_BigCorner__rinv_94578a53cece
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:55.104617+00:00
-- url     : https://prove2.me/theorems/4b31b4c1-438f-5a06-8487-2140d17b254c
-- title:
--   P2 M Lateral Theory Div Db Big Corner  rinv 94578a53cece: P2 M Lateral Theory Div Db Big Corner  rinv 94578a53cece
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  rinv 94578a53cece construction uses the P2 M Lateral Theory Div Db Big Corner  rinv 94578a53cece property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L18-L19

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_b0.hex_11.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormalizedMatrixSpan
import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.BigCorner₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N n : ℕ}

theorem P2M_LateralTheory_DivDb_BigCorner__rinv_94578a53cece (ρ : Γ →* GL (Fin N) C) (g : Γ) : (ρ g : Mat C N) * ρ g⁻¹ = 1 := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«rinv» := P2M_LateralTheory_DivDb_BigCorner__rinv_94578a53cece
