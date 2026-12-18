-- Prove2me | Theorems.hex_8c.hex_67.Thm_GlobalTheory_T_eq_of_nsmul_eq_of_eq_closedPoint_dualNumbers
-- name    : GlobalTheory.T.eq_of_nsmul_eq_of_eq_closedPoint_dualNumbers
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T00:31:39.719491+00:00
-- url     : https://prove2.me/theorems/8c67ddef-4b5a-5563-b80a-89d373ac4dcb
-- title:
--   T: eq of nsmul eq of eq closed Point dual Numbers
-- statement:
--   The T construction uses the eq of nsmul eq of eq closed Point dual Numbers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfNsmulEqOfEqClosedPointDualNumbersStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqOfNsmulEqOfEqClosedPointDualNumbersStatement.lean#L10-L11

import Mathlib
import Definitions.hex_74.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbers
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfNsmulEqOfEqClosedPointDualNumbersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_of_nsmul_eq_of_eq_closedPoint_dualNumbers : ∀ (k : Type) [Field k] (B : Over (Sp (DualNumber k))) [GrpObj B], IsAbelianScheme B → ∀ n : ℕ, (n : k) ≠ 0 → ∀ x x' : 𝟙_ (Over (Sp (DualNumber k))) ⟶ B, x ^ n = x' ^ n → spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x.left = spMap (TrivSqZeroExt.fstHom k k k).toRingHom ≫ x'.left → x = x' := by sorry
