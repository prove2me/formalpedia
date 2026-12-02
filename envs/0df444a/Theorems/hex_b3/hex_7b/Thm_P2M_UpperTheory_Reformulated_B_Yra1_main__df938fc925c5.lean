-- Prove2me | Theorems.hex_b3.hex_7b.Thm_P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5
-- name    : P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:28.38051+00:00
-- url     : https://prove2.me/theorems/b37b53b0-62e8-5c35-a07c-82399ec4c3fd
-- title:
--   P2 M Upper Theory Reformulated B Yra1 main  df938fc925c5: P2 M Upper Theory Reformulated B Yra1 main  df938fc925c5
-- statement:
--   The P2 M Upper Theory Reformulated B Yra1 main  df938fc925c5 construction uses the P2 M Upper Theory Reformulated B Yra1 main  df938fc925c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailAlt.lean#L3-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailAlt.lean#L3-L26

import Mathlib
import Definitions.hex_09.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5.{u_1} :
    ∀ {F : Type u_1} [inst : Field F] {r a : ℕ} (M : Matrix (Fin r) (Fin a) F),
      (∀ (z : Fin a → F), M.mulVec z = (0 : Fin r → F) → z = (0 : Fin a → F)) →
        ∃ (e : Fin a → Fin r), (M.submatrix e id).det ≠ (0 : F) := by sorry

alias «UpperTheory».«Reformulated».«B».«Yra1».«main».«» := P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5
