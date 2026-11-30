-- Prove2me | Theorems.hex_bd.hex_fb.Thm_GlobalTheory_GoodPoint_exists_invariant_gen
-- name    : GlobalTheory.GoodPoint.exists_invariant_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:27:35.573081+00:00
-- url     : https://prove2.me/theorems/bdfb6094-45ff-4382-a0d9-e5eb3bd0078a
-- title:
--   Good Point: exists invariant gen
-- statement:
--   The Good Point construction uses the exists invariant gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L108-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/GoodPtOfIrredOfMulPull.lean#L108-L157

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_d5.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueDescendOfTorsionInvariant
import Definitions.hex_0e.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GoodPtOfIrredOfMulPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.GoodPoint
variable {Y S₀ : Scheme.{0}} {L : LB Y} {G : Type} [CommGroup G]

theorem GlobalTheory.GoodPoint.exists_invariant_gen (hL : L.IsLB) (t : G → (Y ⟶ Y)) (t₁ : t 1 = 𝟙 Y)
    (tm : ∀ a b, t a ≫ t b = t (a * b)) (p : Y ⟶ S₀) (tp : ∀ a, t a ≫ p = p)
    (hp : Function.Surjective p.appTop.hom) (M : Y ⟶ Y) (n : ℕ) (tM : ∀ a, t a ≫ M = M ≫ t (a ^ n)) (x : G)
    (u : LB.Gen (LB.LinComb L (K := Fin 2) (fun k => M ≫ ![t (x ^ n), 𝟙 Y] k) ![1, -1])) (hu : u.IsGen) :
    ∃ U : LB.Gen (LB.LinComb L (K := Fin 2) (fun k => M ≫ ![t ((x ^ n) ^ n), 𝟙 Y] k) ![1, -1]), U.IsGen ∧
      ∀ w, w ^ n = 1 → ∀ y J, Good L y J → val U (t w) y J = val U (𝟙 Y) y J := by sorry
