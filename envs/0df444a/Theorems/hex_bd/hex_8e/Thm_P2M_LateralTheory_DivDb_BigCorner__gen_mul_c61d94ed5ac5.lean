-- Prove2me | Theorems.hex_bd.hex_8e.Thm_P2M_LateralTheory_DivDb_BigCorner__gen_mul_c61d94ed5ac5
-- name    : P2M_LateralTheory_DivDb_BigCorner__gen_mul_c61d94ed5ac5
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:37.531282+00:00
-- url     : https://prove2.me/theorems/bd8eae9b-4fe1-4244-be25-c0a71ae65143
-- title:
--   P2 M Lateral Theory Div Db Big Corner  gen mul c61d94ed5ac5: P2 M Lateral Theory Div Db Big Corner  gen mul c61d94ed5ac5
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  gen mul c61d94ed5ac5 construction uses the P2 M Lateral Theory Div Db Big Corner  gen mul c61d94ed5ac5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L24-L30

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

theorem P2M_LateralTheory_DivDb_BigCorner__gen_mul_c61d94ed5ac5 (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (hN : Normd ρ A)
    {x y : Mat C N} (hx : x ∈ gens ρ A) (hy : y ∈ gens ρ A) : x * y ∈ gens ρ A := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«gen_mul» := P2M_LateralTheory_DivDb_BigCorner__gen_mul_c61d94ed5ac5
