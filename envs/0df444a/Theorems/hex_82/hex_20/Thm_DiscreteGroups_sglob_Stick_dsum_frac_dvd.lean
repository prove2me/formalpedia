-- Prove2me | Theorems.hex_82.hex_20.Thm_DiscreteGroups_sglob_Stick_dsum_frac_dvd
-- name    : DiscreteGroups.sglob.Stick.dsum_frac_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:35:39.993209+00:00
-- url     : https://prove2.me/theorems/82208303-cc1a-5c8b-bb5c-e0db1fedbd1b
-- title:
--   Stick: dsum frac dvd
-- statement:
--   The Stick construction uses the dsum frac dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L169-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L169-L195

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

theorem DiscreteGroups.sglob.Stick.dsum_frac_dvd {p : ℕ} (hp : 2 ≤ p) {f N d b : ℕ} (hN : N * d = p ^ f - 1) (hb : b < N) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i * b % N = N * dsum p (d * b) := by sorry
