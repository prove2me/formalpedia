-- Prove2me | Theorems.hex_92.hex_93.Thm_P2M_UpperTheory_Reformulated_B_Qk57_eval__scale__47e91675d53f
-- name    : P2M_UpperTheory_Reformulated_B_Qk57_eval__scale__47e91675d53f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:54:15.441066+00:00
-- url     : https://prove2.me/theorems/92938fcd-df1a-5924-8295-190cd1336336
-- title:
--   P2 M Upper Theory Reformulated B Qk57 eval  scale  47e91675d53f: P2 M Upper Theory Reformulated B Qk57 eval  scale  47e91675d53f
-- statement:
--   The P2 M Upper Theory Reformulated B Qk57 eval  scale  47e91675d53f construction uses the P2 M Upper Theory Reformulated B Qk57 eval  scale  47e91675d53f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsFurtherBis.lean#L3-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsFurtherBis.lean#L3-L15

import Mathlib
import Definitions.hex_d2.hex_e1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Qk57_eval__scale__47e91675d53f.{u_1, u_2} :
    ∀ {A : Type u_1} {S : Type u_2} [inst : CommRing A] [inst_1 : CommRing S] {n : ℕ} (g : A →+* S) (x : Fin n → S)
    (w : S) {m : ℕ} {a : MvPolynomial (Fin n) A},
    a.IsHomogeneous m → MvPolynomial.eval₂ g (fun (l : Fin n) ↦ w * x l) a = w ^ m * MvPolynomial.eval₂ g x a := by sorry

alias «UpperTheory».«Reformulated».«B».«Qk57».«eval₂_scale».«» := P2M_UpperTheory_Reformulated_B_Qk57_eval__scale__47e91675d53f
