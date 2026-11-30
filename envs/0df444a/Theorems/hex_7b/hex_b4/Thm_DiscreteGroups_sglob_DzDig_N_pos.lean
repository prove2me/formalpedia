-- Prove2me | Theorems.hex_7b.hex_b4.Thm_DiscreteGroups_sglob_DzDig_N_pos
-- name    : DiscreteGroups.sglob.DzDig.N_pos
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:21.111063+00:00
-- url     : https://prove2.me/theorems/7bb41603-41d8-4643-9c44-10f3c28fe2c7
-- title:
--   Dz Dig: N pos
-- statement:
--   The Dz Dig construction uses the N pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L24-L25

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

theorem DiscreteGroups.sglob.DzDig.N_pos {p n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) : 0 < p ^ n - 1 := by sorry
