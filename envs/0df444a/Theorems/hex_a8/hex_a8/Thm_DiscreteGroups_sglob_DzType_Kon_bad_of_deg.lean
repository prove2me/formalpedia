-- Prove2me | Theorems.hex_a8.hex_a8.Thm_DiscreteGroups_sglob_DzType_Kon_bad_of_deg
-- name    : DiscreteGroups.sglob.DzType.Kon.bad_of_deg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:31.875452+00:00
-- url     : https://prove2.me/theorems/a8a828a8-8564-4d4a-9507-a6665787a686
-- title:
--   Kon: bad of deg
-- statement:
--   The Kon construction uses the bad of deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean#L33-L58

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

theorem DiscreteGroups.sglob.DzType.Kon.bad_of_deg [FiniteDimensional (ZMod g) K] (hn : 0 < n) (hfr : Module.finrank (ZMod g) K = n) (z : Kˣ)
    (hz : (minpoly (ZMod g) (z : K)).natDegree ≠ n) : ∃ i ∈ Finset.Icc 1 (n / 2), z ^ g ^ i = z := by sorry
