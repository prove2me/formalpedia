-- Prove2me | Theorems.hex_9b.hex_71.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_isProjSurface_plane
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.isProjSurface_plane
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:25:16.858832+00:00
-- url     : https://prove2.me/theorems/9b717a25-9faa-5459-a725-84f0b7bc94e4
-- title:
--   Generic Finite Maps: is Proj Surface plane
-- statement:
--   The Generic Finite Maps construction uses the is Proj Surface plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L172-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L172-L174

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
open ProjSpace ProjCoh

theorem GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.isProjSurface_plane (k : Type) [Field k] : IsProjSurface k (PSpace k 2) := by sorry
