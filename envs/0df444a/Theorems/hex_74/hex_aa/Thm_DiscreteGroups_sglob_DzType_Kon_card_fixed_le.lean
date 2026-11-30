-- Prove2me | Theorems.hex_74.hex_aa.Thm_DiscreteGroups_sglob_DzType_Kon_card_fixed_le
-- name    : DiscreteGroups.sglob.DzType.Kon.card_fixed_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:34:13.558604+00:00
-- url     : https://prove2.me/theorems/74aa57b6-8c5f-458a-b48c-53ad3f2146ed
-- title:
--   Kon: card fixed le
-- statement:
--   The Kon construction uses the card fixed le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean#L60-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean#L60-L76

import Mathlib
import Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
import Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
open scoped IntermediateField
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]

theorem DiscreteGroups.sglob.DzType.Kon.card_fixed_le [Fintype K] [DecidableEq K] (i : ℕ) (hi : 0 < i) :
    (Finset.univ.filter fun z : Kˣ => z ^ g ^ i = z).card ≤ g ^ i := by sorry
