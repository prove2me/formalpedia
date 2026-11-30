-- Prove2me | Theorems.hex_49.hex_f9.Thm_DiscreteGroups_sglob_DzDig_N_eq
-- name    : DiscreteGroups.sglob.DzDig.N_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:18.104159+00:00
-- url     : https://prove2.me/theorems/49f943cf-0e53-59f9-bf46-fc3228b610d0
-- title:
--   Dz Dig: N eq
-- statement:
--   The Dz Dig construction uses the N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L11-L12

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

theorem DiscreteGroups.sglob.DzDig.N_eq {p n : ℕ} (hp : 2 ≤ p) : p ^ n - 1 = (p - 1) * ee p n := by sorry
