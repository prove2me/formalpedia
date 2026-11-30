-- Prove2me | Theorems.hex_c5.hex_48.Thm_P2M_LateralTheory_DivDb_CycleCount__eig_in_1e3950a4dedb
-- name    : P2M_LateralTheory_DivDb_CycleCount__eig_in_1e3950a4dedb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:23.486124+00:00
-- url     : https://prove2.me/theorems/c5485215-e9d0-53a2-ae5b-ea4210f594b8
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  eig in 1e3950a4dedb: P2 M Lateral Theory Div Db Cycle Count  eig in 1e3950a4dedb
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  eig in 1e3950a4dedb construction uses the P2 M Lateral Theory Div Db Cycle Count  eig in 1e3950a4dedb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L24-L36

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

theorem P2M_LateralTheory_DivDb_CycleCount__eig_in_1e3950a4dedb [IsAlgClosed C] (W : Submodule C (Fin N → C)) (M : Mat C N)
    (hW : ∀ u ∈ W, M *ᵥ u ∈ W) (hne : ∃ u ∈ W, u ≠ 0) :
    ∃ u ∈ W, u ≠ 0 ∧ ∃ c : C, M *ᵥ u = c • u := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«eig_in» := P2M_LateralTheory_DivDb_CycleCount__eig_in_1e3950a4dedb
