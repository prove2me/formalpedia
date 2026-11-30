-- Prove2me | Theorems.hex_c0.hex_69.Thm_DiscreteGroups_sglob_DzDig_card_primeFactors_pos
-- name    : DiscreteGroups.sglob.DzDig.card_primeFactors_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:50:06.4864+00:00
-- url     : https://prove2.me/theorems/c0692d30-f2cd-4f0f-b02c-d5e84320b20b
-- title:
--   Dz Dig: card prime Factors pos
-- statement:
--   The Dz Dig construction uses the card prime Factors pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L112-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L112-L114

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

theorem DiscreteGroups.sglob.DzDig.card_primeFactors_pos {N : ℕ} (hN : 2 ≤ N) : 1 ≤ #N.primeFactors := by sorry
