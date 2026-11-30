-- Prove2me | Theorems.hex_9b.hex_d2.Thm_GroundTheory_ProfCoh_card_addMonoidHom_zmod_le
-- name    : GroundTheory.ProfCoh.card_addMonoidHom_zmod_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:32.012103+00:00
-- url     : https://prove2.me/theorems/9bd23322-0899-5bb1-a3dc-9f557c2c06f2
-- title:
--   Prof Coh: card add Monoid Hom zmod le
-- statement:
--   The Prof Coh construction uses the card add Monoid Hom zmod le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/Torsion.lean#L98-L100

import Mathlib
import Definitions.hex_07.hex_64.Def_GroundTheory_ProfiniteCohomology_TorsionDualFinite
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Function
variable {n : ℕ}
variable [NeZero n]

theorem GroundTheory.ProfCoh.card_addMonoidHom_zmod_le {A : Type*} [AddCommGroup A] [Finite A] :
    Nat.card (A →+ ZMod n) ≤ Nat.card A := by sorry
