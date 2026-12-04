-- Prove2me | Theorems.hex_77.hex_67.Thm_GlobalTheory_ChTor_exists_weil_function
-- name    : GlobalTheory.ChTor.exists_weil_function
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:33:20.727615+00:00
-- url     : https://prove2.me/theorems/77679206-090a-5737-bc72-4ab799d916ec
-- title:
--   Ch Tor: exists weil function
-- statement:
--   The Ch Tor construction uses the exists weil function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsWeilFunction.lean#L28-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/ExistsWeilFunction.lean#L28-L87

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_96.hex_1b.Def_Development_AbelianVarietyTheory_Statements_ChartPoints_ChartPt
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_96.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsWeilFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChTor
open GlobalTheory GlobalTheory.ChTor

theorem GlobalTheory.ChTor.exists_weil_function : ∀ (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (A : Out.PolAV (Sp C)), ∃ e : ℕ → Pts A.A → Pts A.A → Cˣ, ∀ k : ℕ, 1 ≤ k → (∀ z s : Pts A.A, z ^ k = 1 → s ^ k = 1 → ∀ w : Cˣ, Out.WeilIs A.A A.L (k : ℤ) z s (unitOn w) ↔ w = e k z s) ∧ (∀ z z' s : Pts A.A, z ^ k = 1 → z' ^ k = 1 → s ^ k = 1 → e k (z * z') s = e k z s * e k z' s ∧ e k s (z * z') = e k s z * e k s z') ∧ (∀ (l : ℕ) (z s : Pts A.A), 1 ≤ l → z ^ k = 1 → s ^ (k * l) = 1 → e (k * l) z s = e k z (s ^ l)) ∧ ∀ κ : Pts A.A → Cˣ, (∀ z z', z ^ k = 1 → z' ^ k = 1 → κ (z * z') = κ z * κ z') → ∃! s : Pts A.A, s ^ k = 1 ∧ ∀ z, z ^ k = 1 → e k z s = κ z := by sorry
