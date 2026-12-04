-- Prove2me | Theorems.hex_aa.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_IsProjSurface_degCh2_toMod
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface.degCh2_toMod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:27:20.647875+00:00
-- url     : https://prove2.me/theorems/aa9f4ed0-1d20-5cb2-a516-d3ceff134d38
-- title:
--   Is Proj Surface: deg Ch2 to Mod
-- statement:
--   The Is Proj Surface construction uses the deg Ch2 to Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L132-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L132-L162

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
variable {k : Type} [Field k] {T : Scheme.{0}} [Algebra k Γ(T, ⊤)] {E F : T.Modules} {r : ℕ}
variable [IsIntegral T]

theorem GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.IsProjSurface.degCh2_toMod (hT : IsProjSurface k T) {L : LB T} (hL : L.IsLB) :
    degCh2 k (toMod L) = (interNum k (structureModule T) ![L, L] : ℚ) / 2 := by sorry
