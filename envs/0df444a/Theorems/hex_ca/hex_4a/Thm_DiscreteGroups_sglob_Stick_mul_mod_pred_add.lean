-- Prove2me | Theorems.hex_ca.hex_4a.Thm_DiscreteGroups_sglob_Stick_mul_mod_pred_add
-- name    : DiscreteGroups.sglob.Stick.mul_mod_pred_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:34:58.060351+00:00
-- url     : https://prove2.me/theorems/ca4a3bdc-72e4-5678-b9e7-a17a28885075
-- title:
--   Stick: mul mod pred add
-- statement:
--   The Stick construction uses the mul mod pred add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L79-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L79-L119

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick

theorem DiscreteGroups.sglob.Stick.mul_mod_pred_add {A B a : ℕ} (ha : a < A * B - 1) :
    A * a % (A * B - 1) + (A * B - 1) * (a / B) = A * a := by sorry
