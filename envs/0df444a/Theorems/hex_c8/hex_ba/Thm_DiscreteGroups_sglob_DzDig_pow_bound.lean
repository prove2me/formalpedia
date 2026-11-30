-- Prove2me | Theorems.hex_c8.hex_ba.Thm_DiscreteGroups_sglob_DzDig_pow_bound
-- name    : DiscreteGroups.sglob.DzDig.pow_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:12.900935+00:00
-- url     : https://prove2.me/theorems/c8ba1efa-689d-49bf-9825-0619d2ca0adb
-- title:
--   Dz Dig: pow bound
-- statement:
--   The Dz Dig construction uses the pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L68-L74

import Mathlib
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzDig
open Finset

theorem DiscreteGroups.sglob.DzDig.pow_bound : ∀ t, 4 ≤ t → (t + 1) * t ≤ 4 * 2 ^ t := by sorry
