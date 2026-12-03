-- Prove2me | Theorems.hex_95.hex_8a.Thm_UpperTheory_Reformulated_B_AntidiagonalTranspose_conj_right
-- name    : UpperTheory.Reformulated.B.AntidiagonalTranspose.conj_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T21:30:12.141942+00:00
-- url     : https://prove2.me/theorems/958a4810-8ce8-55be-8f4a-ce61f161dabc
-- title:
--   Antidiagonal Transpose: conj right
-- statement:
--   The Antidiagonal Transpose construction uses the conj right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AntidiagonalTranspose.lean#L168-L173

import Mathlib
import Definitions.hex_cb.hex_c3.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AntidiagonalTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.AntidiagonalTranspose.conj_right :
    ∀ {G R : Type} [inst : Group G] [inst_1 : CommRing R] {m : ℕ} (h : GL (Fin m) R) (r : G →* UpperTheory.Reformulated.B.AntidiagonalTranspose.GG m R)
      (g : G),
      ((UpperTheory.Reformulated.B.AntidiagonalTranspose.conjBy h r : G → UpperTheory.Reformulated.B.AntidiagonalTranspose.GG m R) g).right = ((r : G → UpperTheory.Reformulated.B.AntidiagonalTranspose.GG m R) g).right := by sorry
