-- Prove2me | Theorems.hex_c0.hex_e5.Thm_P2M_LateralTheory_DivDb_UnitFactorizationTheorem___mul_f64e4840db09
-- name    : P2M_LateralTheory_DivDb_UnitFactorizationTheorem___mul_f64e4840db09
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:12:44.903256+00:00
-- url     : https://prove2.me/theorems/c0e52fa1-1883-58be-a672-0ee795a41d69
-- title:
--   P2 M Lateral Theory Div Db Unit Factorization Theorem   mul f64e4840db09: P2 M Lateral Theory Div Db Unit Factorization Theorem   mul f64e4840db09
-- statement:
--   The P2 M Lateral Theory Div Db Unit Factorization Theorem   mul f64e4840db09 construction uses the P2 M Lateral Theory Div Db Unit Factorization Theorem   mul f64e4840db09 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L243-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/UnitFactorizationTheorem.lean#L243-L247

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

theorem P2M_LateralTheory_DivDb_UnitFactorizationTheorem___mul_f64e4840db09 (hp : Sys p) (hE : MUnits A p E) (M M' : Matrix {j // j ∈ Bk E r} {j // j ∈ Bk E r} C) :
    Ψ p E r (M * M') = Ψ p E r M * Ψ p E r M' := by sorry

alias «LateralTheory».«DivDb».«UnitFactorizationTheorem».«Ψ_mul» := P2M_LateralTheory_DivDb_UnitFactorizationTheorem___mul_f64e4840db09
