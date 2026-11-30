-- Prove2me | Theorems.hex_bb.hex_c0.Thm_DiscreteGroups_sglob_DzType_Kon_card_bad_le
-- name    : DiscreteGroups.sglob.DzType.Kon.card_bad_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:52:21.850368+00:00
-- url     : https://prove2.me/theorems/bbc03cd8-be33-50ad-b6de-0d4ba0ded9a4
-- title:
--   Kon: card bad le
-- statement:
--   The Kon construction uses the card bad le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OrbitOfAgree.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/OrbitOfAgree.lean#L13-L29

import Mathlib
import Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic
import Definitions.hex_50.hex_00.Def_Development_DiscreteGroups_GlobalIrreducibility_OrbitOfAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
open scoped Classical

theorem DiscreteGroups.sglob.DzType.Kon.card_bad_le [Fintype K] [DecidableEq K] :
    (Finset.univ.filter fun z : Kˣ => ∃ i ∈ Finset.Icc 1 (n / 2), z ^ g ^ i = z).card ≤
      (n / 2) * g ^ (n / 2) := by sorry
