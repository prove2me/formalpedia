-- Prove2me | Theorems.hex_68.hex_0c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DiagonalPowerBalanced_diagOnX_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.diagOnX_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:06:19.690538+00:00
-- url     : https://prove2.me/theorems/680cd5b3-c665-531d-a693-88f8d53e84ec
-- title:
--   Diagonal Power Balanced: diag On X iff
-- statement:
--   The Diagonal Power Balanced construction uses the diag On X iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/JetGauges/DiagonalPowerBalanced.lean#L52-L61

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.DiagonalPowerBalanced.diagOnX_iff {D' D : DegPre R} {n : ℕ} (p : IsPowDeg D' D n) (A : D'.X → D'.X)
    (a : D.X → D.X) : DiagOnX p A a ↔ A = diagX p a := by sorry
