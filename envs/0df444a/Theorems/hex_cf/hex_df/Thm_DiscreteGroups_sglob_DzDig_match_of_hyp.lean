-- Prove2me | Theorems.hex_cf.hex_df.Thm_DiscreteGroups_sglob_DzDig_match_of_hyp
-- name    : DiscreteGroups.sglob.DzDig.match_of_hyp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:45:17.839103+00:00
-- url     : https://prove2.me/theorems/cfdfc63f-9be3-5404-b7ab-1280a5a8db7f
-- title:
--   Dz Dig: match of hyp
-- statement:
--   The Dz Dig construction uses the match of hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L168-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigShift.lean#L168-L194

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

theorem DiscreteGroups.sglob.DzDig.match_of_hyp {p n k k' u : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n)
    (H : ∀ b : ℕ, Stick.dsum p ((u * k + b * ee p n) % (p ^ n - 1)) + Stick.dsum p (u * k' % (p ^ n - 1))
        = Stick.dsum p ((u * k' + b * ee p n) % (p ^ n - 1)) + Stick.dsum p (u * k % (p ^ n - 1))) :
    ∃ j < n, p ^ j * (u * k % (p ^ n - 1)) % (p ^ n - 1) / ee p n = u * k' % (p ^ n - 1) / ee p n := by sorry
