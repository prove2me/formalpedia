-- Prove2me | Theorems.hex_49.hex_b4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GenericFiniteMaps_isGenFinite_id
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.isGenFinite_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:27:38.465486+00:00
-- url     : https://prove2.me/theorems/49b4bc68-d8e7-5b53-8638-3bd3f20a63fb
-- title:
--   Generic Finite Maps: is Gen Finite id
-- statement:
--   The Generic Finite Maps construction uses the is Gen Finite id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L164-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/GenericFiniteMaps.lean#L164-L168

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps.isGenFinite_id : IsGenFinite (𝟙 T) 1 := by sorry
