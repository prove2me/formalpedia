-- Prove2me | Theorems.hex_9e.hex_9f.Thm_DiscreteGroups_sglob_DzDig_diff_mod
-- name    : DiscreteGroups.sglob.DzDig.diff_mod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:46.125228+00:00
-- url     : https://prove2.me/theorems/9e9fcf18-5bb0-5ae1-a968-c500ee18daa8
-- title:
--   Dz Dig: diff mod
-- statement:
--   The Dz Dig construction uses the diff mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigCover.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigCover.lean#L39-L54

import Mathlib
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover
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

theorem DiscreteGroups.sglob.DzDig.diff_mod {N a b u : ℕ} (hN : 0 < N) (hle : u * b % N ≤ u * a % N) :
    u * (a % N + (N - b % N)) % N = u * a % N - u * b % N := by sorry
