-- Prove2me | Theorems.hex_55.hex_3f.Thm_UpperTheory_Reformulated_B_Qh10_fin_of_hom
-- name    : UpperTheory.Reformulated.B.Qh10.fin_of_hom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:50.178023+00:00
-- url     : https://prove2.me/theorems/553f9999-ce4b-4977-916b-317d01f85d0f
-- title:
--   Qh10: fin of hom
-- statement:
--   The Qh10 construction uses the fin of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FinOfHom.lean#L3-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FinOfHom.lean#L3-L22

import Mathlib
import Definitions.hex_3a.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FinOfHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh10.fin_of_hom :
    ∀ {S R M : Type} [inst : CommRing S] [inst_1 : CommRing R]
    [inst_2 : AddCommGroup M] [inst_3 : _root_.Module S M] [inst_4 : _root_.Module R M] [Module.Finite S M] (f : S → R),
    (∀ (a : S) (m : M), a • m = f a • m) → Module.Finite R M := by sorry
