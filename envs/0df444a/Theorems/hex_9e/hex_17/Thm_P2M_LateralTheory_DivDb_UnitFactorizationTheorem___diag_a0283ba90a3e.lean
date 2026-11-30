-- Prove2me | Theorems.hex_9e.hex_17.Thm_P2M_LateralTheory_DivDb_UnitFactorizationTheorem___diag_a0283ba90a3e
-- name    : P2M_LateralTheory_DivDb_UnitFactorizationTheorem___diag_a0283ba90a3e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:14:00.812805+00:00
-- url     : https://prove2.me/theorems/9e170f1b-a61d-405f-b1b7-3f5376d58345
-- title:
--   P2 M Lateral Theory Div Db Unit Factorization Theorem   diag a0283ba90a3e: P2 M Lateral Theory Div Db Unit Factorization Theorem   diag a0283ba90a3e
-- statement:
--   The P2 M Lateral Theory Div Db Unit Factorization Theorem   diag a0283ba90a3e construction uses the P2 M Lateral Theory Div Db Unit Factorization Theorem   diag a0283ba90a3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L274-L286
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L274-L286

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_22.hex_a3.Def_Development_EtaleCohomology_DivisorCycles_UnitFactorizationTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.UnitFactorizationTheorem
open LateralTheory.DivDb
variable {C : Type} [Field C] {N n : ℕ}
variable {p : Fin n → Mat C N} {A : Subalgebra C (Mat C N)} {E : Fin n → Fin n → Mat C N} {r : Fin n}

theorem P2M_LateralTheory_DivDb_UnitFactorizationTheorem___diag_a0283ba90a3e (hp : Sys p) (hE : MUnits A p E) (D : {j // j ∈ Bk E r} → C) :
    Ψ p E r (Matrix.diagonal D) = Dg p (dd E r D) := by sorry

alias «LateralTheory».«DivDb».«UnitFactorizationTheorem».«Ψ_diag» := P2M_LateralTheory_DivDb_UnitFactorizationTheorem___diag_a0283ba90a3e
