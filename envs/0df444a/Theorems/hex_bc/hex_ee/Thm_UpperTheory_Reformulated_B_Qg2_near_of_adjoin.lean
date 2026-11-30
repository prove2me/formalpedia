-- Prove2me | Theorems.hex_bc.hex_ee.Thm_UpperTheory_Reformulated_B_Qg2_near_of_adjoin
-- name    : UpperTheory.Reformulated.B.Qg2.near_of_adjoin
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:40.933196+00:00
-- url     : https://prove2.me/theorems/bcee5ef2-b394-4d9c-a3de-f906ce948b47
-- title:
--   Qg2: near of adjoin
-- statement:
--   The Qg2 construction uses the near of adjoin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NearOfAdjoin.lean#L3-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NearOfAdjoin.lean#L3-L29

import Mathlib
import Definitions.hex_01.hex_c7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NearOfAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qg2.near_of_adjoin :
    ∀ {P L : Type} [inst : CommRing P] [inst_1 : CommRing L]
    [inst_2 : Algebra P L] (G : Set L),
    (∀ g ∈ G, IsNilpotent g) →
      ∀ x ∈ Algebra.adjoin P G, ∃ (p : P), IsNilpotent (x - (Algebra.algebraMap P L : P → L) p) := by sorry
