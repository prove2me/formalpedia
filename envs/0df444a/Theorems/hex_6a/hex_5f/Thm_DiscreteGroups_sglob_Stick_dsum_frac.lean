-- Prove2me | Theorems.hex_6a.hex_5f.Thm_DiscreteGroups_sglob_Stick_dsum_frac
-- name    : DiscreteGroups.sglob.Stick.dsum_frac
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:34:43.691238+00:00
-- url     : https://prove2.me/theorems/6a5fdd93-9bd6-510e-8d97-d0fa37751809
-- title:
--   Stick: dsum frac
-- statement:
--   The Stick construction uses the dsum frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L139-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDigits.lean#L139-L167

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

theorem DiscreteGroups.sglob.Stick.dsum_frac {p : ℕ} (hp : 2 ≤ p) {f a : ℕ} (ha : a < p ^ f - 1) :
    (p - 1) * ∑ i ∈ Finset.range f, p ^ i * a % (p ^ f - 1) = (p ^ f - 1) * dsum p a := by sorry
