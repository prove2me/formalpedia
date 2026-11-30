-- Prove2me | Theorems.hex_bd.hex_ef.Thm_GroundTheory_ProfCoh_card_pow_le_card_coindRes
-- name    : GroundTheory.ProfCoh.card_pow_le_card_coindRes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:01:00.146508+00:00
-- url     : https://prove2.me/theorems/bdef8eaa-a951-4a9e-8d37-4cffd09561f6
-- title:
--   Prof Coh: card pow le card coind Res
-- statement:
--   The Prof Coh construction uses the card pow le card coind Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L421-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/MainCoind.lean#L421-L427

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [CompactSpace G]

theorem GroundTheory.ProfCoh.card_pow_le_card_coindRes {H : OpenSubgroup G} [(H : Subgroup G).Normal]
    {M : Rep.{u} k G} [Finite M] [Finite (G ⧸ (H : Subgroup G))] :
    Nat.card M ^ Nat.card (G ⧸ (H : Subgroup G)) ≤ Nat.card (coindRes H M) := by sorry
