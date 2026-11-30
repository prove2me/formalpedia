-- Prove2me | Theorems.hex_d9.hex_92.Thm_P2M_LateralTheory_DivDb_CycleCount__cyc_04d8f3f7df16
-- name    : P2M_LateralTheory_DivDb_CycleCount__cyc_04d8f3f7df16
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:21.376772+00:00
-- url     : https://prove2.me/theorems/d992c70e-6ac4-53b3-b586-bec08c99d281
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  cyc 04d8f3f7df16: P2 M Lateral Theory Div Db Cycle Count  cyc 04d8f3f7df16
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  cyc 04d8f3f7df16 construction uses the P2 M Lateral Theory Div Db Cycle Count  cyc 04d8f3f7df16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L70-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L70-L129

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

theorem P2M_LateralTheory_DivDb_CycleCount__cyc_04d8f3f7df16 [IsAlgClosed C] [CharZero C] {n : ℕ} (p : Fin n → Mat C N) (y : Mat C N) (π : Equiv.Perm (Fin n))
    (hS : Sys p) (hy : IsUnit y) (hπ : ∀ j, y * p j = p (π j) * y) (j : Fin n) :
    ∃ S : Finset C, S.card = Function.minimalPeriod π j ∧ ∀ l ∈ S, ∃ w : Fin N → C, w ≠ 0 ∧
      y *ᵥ w = l • w ∧ ∀ k, ¬ π.SameCycle j k → p k *ᵥ w = 0 := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«cyc» := P2M_LateralTheory_DivDb_CycleCount__cyc_04d8f3f7df16
