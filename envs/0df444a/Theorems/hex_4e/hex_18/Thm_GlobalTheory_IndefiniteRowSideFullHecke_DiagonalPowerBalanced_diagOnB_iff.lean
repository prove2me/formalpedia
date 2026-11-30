-- Prove2me | Theorems.hex_4e.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_diagOnB_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.diagOnB_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:06:19.150332+00:00
-- url     : https://prove2.me/theorems/4e183919-90da-5f1e-89ff-2fd7db7ee210
-- title:
--   Diagonal Power Balanced: diag On B iff
-- statement:
--   The Diagonal Power Balanced construction uses the diag On B iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean#L40-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean#L40-L50

import Mathlib
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_70.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DiagonalPowerBalanced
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.diagOnB_iff {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (F : D'.P.A ⟶ D'.P.A)
    (f : D.P.A ⟶ D.P.A) : DiagOnB p F f ↔ F = diagB p f := by sorry
