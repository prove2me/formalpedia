-- Prove2me | Theorems.hex_64.hex_66.Thm_P2M_LateralTheory_DivDb_CycleCount__eig_root_074c90e224d8
-- name    : P2M_LateralTheory_DivDb_CycleCount__eig_root_074c90e224d8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:36.857678+00:00
-- url     : https://prove2.me/theorems/6466c876-e567-536b-be5d-678b4d52cd97
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  eig root 074c90e224d8: P2 M Lateral Theory Div Db Cycle Count  eig root 074c90e224d8
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  eig root 074c90e224d8 construction uses the P2 M Lateral Theory Div Db Cycle Count  eig root 074c90e224d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L38-L44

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

theorem P2M_LateralTheory_DivDb_CycleCount__eig_root_074c90e224d8 (y : Mat C N) (l : C) (w : Fin N → C) (hw : w ≠ 0) (h : y *ᵥ w = l • w) :
    y.charpoly.IsRoot l := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«eig_root» := P2M_LateralTheory_DivDb_CycleCount__eig_root_074c90e224d8
