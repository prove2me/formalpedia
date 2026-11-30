-- Prove2me | Theorems.hex_69.hex_cf.Thm_GlobalTheory_UPel_HT_Datum_compact_of_a_eq_zero
-- name    : GlobalTheory.UPel.HT.Datum.compact_of_a_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:13:52.117013+00:00
-- url     : https://prove2.me/theorems/69cfc093-d992-530d-9cc6-4ac98cc28dbc
-- title:
--   Datum: compact of a eq zero
-- statement:
--   The Datum construction uses the compact of a eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCompactOfMEqOne.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotCompactOfMEqOne.lean#L95-L98

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct
attribute [instance] Datum.fld Datum.nf Datum.cm Datum.rng Datum.alg _root_.GlobalTheory.UPel.HT.Datum.acg Datum.modO
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.UPel.HT.Datum.compact_of_a_eq_zero (D : Datum p) (ha : D.a = 0) : D.Compact := by sorry
