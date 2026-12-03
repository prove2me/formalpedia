-- Prove2me | Theorems.hex_83.hex_ac.Thm_UpperTheory_Reformulated_B_SignActionTheta_map_conjBy
-- name    : UpperTheory.Reformulated.B.SignActionTheta.map_conjBy
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T21:15:51.008914+00:00
-- url     : https://prove2.me/theorems/83ac6247-3e61-5a13-a79c-339fadc88fb2
-- title:
--   Sign Action Theta: map conj By
-- statement:
--   The Sign Action Theta construction uses the map conj By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L185-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SignActionTheta.lean#L185-L199

import Mathlib
import Definitions.hex_b9.hex_c0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SignActionTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SignActionTheta.map_conjBy :
    ∀ {G R S : Type} [inst : Group G] [inst_1 : CommRing R] [inst_2 : CommRing S] {m : ℕ} (f : R →+* S) (h : GL (Fin m) R)
      (r : G →* UpperTheory.Reformulated.B.SignActionTheta.GG m R),
      (UpperTheory.Reformulated.B.SignActionTheta.map f).comp (UpperTheory.Reformulated.B.SignActionTheta.conjBy h r) =
        UpperTheory.Reformulated.B.SignActionTheta.conjBy ((Matrix.GeneralLinearGroup.map f : GL (Fin m) R → GL (Fin m) S) h)
          ((UpperTheory.Reformulated.B.SignActionTheta.map f).comp r) := by sorry
