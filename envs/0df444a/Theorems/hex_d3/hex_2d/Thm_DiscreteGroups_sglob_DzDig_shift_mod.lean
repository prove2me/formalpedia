-- Prove2me | Theorems.hex_d3.hex_2d.Thm_DiscreteGroups_sglob_DzDig_shift_mod
-- name    : DiscreteGroups.sglob.DzDig.shift_mod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:03.016342+00:00
-- url     : https://prove2.me/theorems/d32df4b9-1fc9-531c-ac98-f780e7eec182
-- title:
--   Dz Dig: shift mod
-- statement:
--   The Dz Dig construction uses the shift mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L52-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L52-L72

import Definitions.hex_fc.hex_f4.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDigits
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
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

theorem DiscreteGroups.sglob.DzDig.shift_mod {M e r b : ℕ} (he : 0 < e) (hr : r < M * e) :
    (r + b * e) % (M * e) = ((r / e + b) % M) * e + r % e := by sorry
