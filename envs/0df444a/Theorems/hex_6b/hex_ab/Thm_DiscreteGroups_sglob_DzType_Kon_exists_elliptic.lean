-- Prove2me | Theorems.hex_6b.hex_ab.Thm_DiscreteGroups_sglob_DzType_Kon_exists_elliptic
-- name    : DiscreteGroups.sglob.DzType.Kon.exists_elliptic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:34:36.841864+00:00
-- url     : https://prove2.me/theorems/6babde23-e995-449b-9a21-dcd4136fa09c
-- title:
--   Kon: exists elliptic
-- statement:
--   The Kon construction uses the exists elliptic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsElliptic.lean#L13-L31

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

theorem DiscreteGroups.sglob.DzType.Kon.exists_elliptic [FiniteDimensional (ZMod g) K] (hfr : Module.finrank (ZMod g) K = n) (z : Kˣ)
    (hz : (minpoly (ZMod g) (z : K)).natDegree = n) :
    ∃ y : Gn g n, Irreducible (y : Mt g n).charpoly ∧ aeval (z : K) (y : Mt g n).charpoly = 0 := by sorry
