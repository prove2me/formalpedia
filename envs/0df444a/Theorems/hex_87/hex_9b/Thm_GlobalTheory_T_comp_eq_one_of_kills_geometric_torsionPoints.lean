-- Prove2me | Theorems.hex_87.hex_9b.Thm_GlobalTheory_T_comp_eq_one_of_kills_geometric_torsionPoints
-- name    : GlobalTheory.T.comp_eq_one_of_kills_geometric_torsionPoints
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:40:54.940075+00:00
-- url     : https://prove2.me/theorems/879b292a-e212-5982-8307-bf7dec251ded
-- title:
--   T: comp eq one of kills geometric torsion Points
-- statement:
--   The T construction uses the comp eq one of kills geometric torsion Points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOneOfKillsGeometricTorsionPointsStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOneOfKillsGeometricTorsionPointsStatement.lean#L10-L11

import Mathlib
import Definitions.hex_17.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfKillsGeometricTorsionPoints
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_37.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfKillsGeometricTorsionPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.comp_eq_one_of_kills_geometric_torsionPoints : ∀ (K : Type) [Field K] (A C : AbVar K) (f : A ⟶ C) (n : ℕ), (n : K) ≠ 0 → (∀ x : A.Pt, x ^ n = 1 → x ≫ f.hom = 1) → ∀ (T : Over (Sp K)) (x : T ⟶ A.X), x ^ n = 1 → x ≫ f.hom = 1 := by sorry
