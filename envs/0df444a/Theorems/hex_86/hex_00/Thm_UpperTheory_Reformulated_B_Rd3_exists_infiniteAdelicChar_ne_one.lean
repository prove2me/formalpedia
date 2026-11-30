-- Prove2me | Theorems.hex_86.hex_00.Thm_UpperTheory_Reformulated_B_Rd3_exists_infiniteAdelicChar_ne_one
-- name    : UpperTheory.Reformulated.B.Rd3.exists_infiniteAdelicChar_ne_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:05.729415+00:00
-- url     : https://prove2.me/theorems/8600c9d7-1884-5026-9c48-fcefb1724bf9
-- title:
--   Rd3: exists infinite Adelic Char ne one
-- statement:
--   The Rd3 construction uses the exists infinite Adelic Char ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsInfiniteAdelicCharNeOne.lean#L4-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsInfiniteAdelicCharNeOne.lean#L4-L21

import Mathlib
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_ed.hex_19.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsInfiniteAdelicCharNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Rd3.exists_infiniteAdelicChar_ne_one :
    ∀ {F : Type} [inst : Field F] [inst_1 : NumberField F]
    (w : NumberField.InfinitePlace F),
    ∃ (z : w.Completion),
      (GroundTheory.Global.infiniteAdelicChar F w : w.Completion → Circle) z ≠
        (1 : Circle) := by sorry
