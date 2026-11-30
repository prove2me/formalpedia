-- Prove2me | Theorems.hex_d6.hex_1b.Thm_P2M_LateralTheory_DivDb_BigCorner__normd_span_7800bcbf2f9b
-- name    : P2M_LateralTheory_DivDb_BigCorner__normd_span_7800bcbf2f9b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:54.08366+00:00
-- url     : https://prove2.me/theorems/d61b3da4-8e27-5b9c-9d14-dc5a5f00db07
-- title:
--   P2 M Lateral Theory Div Db Big Corner  normd span 7800bcbf2f9b: P2 M Lateral Theory Div Db Big Corner  normd span 7800bcbf2f9b
-- statement:
--   The P2 M Lateral Theory Div Db Big Corner  normd span 7800bcbf2f9b construction uses the P2 M Lateral Theory Div Db Big Corner  normd span 7800bcbf2f9b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L77-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/BigCorner2.lean#L77-L89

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

theorem P2M_LateralTheory_DivDb_BigCorner__normd_span_7800bcbf2f9b (ρ : Γ →* GL (Fin N) C) (A : Subalgebra C (Mat C N)) (hN : Normd ρ A) (g : Γ)
    {x : Mat C N} (hx : x ∈ Submodule.span C (gens ρ A)) :
    (ρ g : Mat C N) * x * (ρ g⁻¹ : Mat C N) ∈ Submodule.span C (gens ρ A) := by sorry

alias «LateralTheory».«DivDb».«BigCorner₂».«normd_span» := P2M_LateralTheory_DivDb_BigCorner__normd_span_7800bcbf2f9b
