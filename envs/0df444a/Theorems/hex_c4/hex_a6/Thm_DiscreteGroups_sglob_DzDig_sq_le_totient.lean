-- Prove2me | Theorems.hex_c4.hex_a6.Thm_DiscreteGroups_sglob_DzDig_sq_le_totient
-- name    : DiscreteGroups.sglob.DzDig.sq_le_totient
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:50:22.620953+00:00
-- url     : https://prove2.me/theorems/c4a63297-b90f-54bc-81ca-c5245f615df5
-- title:
--   Dz Dig: sq le totient
-- statement:
--   The Dz Dig construction uses the sq le totient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigTot.lean#L90-L110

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

theorem DiscreteGroups.sglob.DzDig.sq_le_totient {N : ℕ} (hN : 2 ≤ N) :
    N ^ 2 ≤ 4 * (2 * #N.primeFactors - 1) * N.totient ^ 2 := by sorry
