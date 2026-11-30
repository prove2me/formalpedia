-- Prove2me | Theorems.hex_4d.hex_03.Thm_P2M_LateralTheory_DivDb_CycleCount__aeval_eig_69e49c8c0530
-- name    : P2M_LateralTheory_DivDb_CycleCount__aeval_eig_69e49c8c0530
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:21.620353+00:00
-- url     : https://prove2.me/theorems/4d0398fb-1cbe-52c6-82b0-5a5702b3f722
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  aeval eig 69e49c8c0530: P2 M Lateral Theory Div Db Cycle Count  aeval eig 69e49c8c0530
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  aeval eig 69e49c8c0530 construction uses the P2 M Lateral Theory Div Db Cycle Count  aeval eig 69e49c8c0530 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L50-L56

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

theorem P2M_LateralTheory_DivDb_CycleCount__aeval_eig_69e49c8c0530 (y : Mat C N) (l : C) (w : Fin N → C) (h : y *ᵥ w = l • w) (q : C[X]) :
    (aeval y q) *ᵥ w = q.eval l • w := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«aeval_eig» := P2M_LateralTheory_DivDb_CycleCount__aeval_eig_69e49c8c0530
