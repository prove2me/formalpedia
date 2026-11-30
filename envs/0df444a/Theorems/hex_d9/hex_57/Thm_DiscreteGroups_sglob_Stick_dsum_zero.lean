-- Prove2me | Theorems.hex_d9.hex_57.Thm_DiscreteGroups_sglob_Stick_dsum_zero
-- name    : DiscreteGroups.sglob.Stick.dsum_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:34:57.94513+00:00
-- url     : https://prove2.me/theorems/d957d292-5445-5148-8c9e-5676b6809ef7
-- title:
--   Stick: dsum zero
-- statement:
--   The Stick construction uses the dsum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L11-L11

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

theorem DiscreteGroups.sglob.Stick.dsum_zero (p : ℕ) : dsum p 0 = 0 := by sorry
