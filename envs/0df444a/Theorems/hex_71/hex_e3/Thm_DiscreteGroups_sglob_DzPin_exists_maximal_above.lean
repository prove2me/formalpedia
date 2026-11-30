-- Prove2me | Theorems.hex_71.hex_e3.Thm_DiscreteGroups_sglob_DzPin_exists_maximal_above
-- name    : DiscreteGroups.sglob.DzPin.exists_maximal_above
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:27:18.837135+00:00
-- url     : https://prove2.me/theorems/71e36a6a-f4eb-57fc-8de1-6767f4a01c36
-- title:
--   Dz Pin: exists maximal above
-- statement:
--   The Dz Pin construction uses the exists maximal above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinB.lean#L13-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzPinB.lean#L13-L24

import Mathlib
import Definitions.hex_2c.hex_ef.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinA
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Definitions.hex_a6.hex_78.Def_Development_DiscreteGroups_GlobalIrreducibility_DzPinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Polynomial
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzPin

theorem DiscreteGroups.sglob.DzPin.exists_maximal_above (L : Type) [Field L] [NumberField L] (p : ℕ) [hp : Fact p.Prime] :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 L) ∈ Q := by sorry
