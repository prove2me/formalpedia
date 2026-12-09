-- Prove2me | Theorems.hex_c1.hex_a6.Thm_GlobalTheory_ThetaConst_map_val_eq
-- name    : GlobalTheory.ThetaConst.map_val_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T06:49:55.208764+00:00
-- url     : https://prove2.me/theorems/c1a68266-7255-52a1-81c9-6c6a204cc6e4
-- title:
--   Theta Const: map val eq
-- statement:
--   The Theta Const construction uses the map val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsTauZeroNonzeroAll.lean#L98-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsTauZeroNonzeroAll.lean#L98-L112

import Mathlib
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_07.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLevGrpAndSpan
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsEtaRuleExistsUniqueMemSec
import Definitions.hex_ca.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShiftNullValNeZero
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfEvalGridEqZeroOfTotalDegreeLe
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.ShFam GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
variable {R : ℕ} {J : Type} [Fintype J] {n : ℕ} {cf : J → ℤ} {x : J → Fin n → LatMod Dw (R ^ 4)}

theorem GlobalTheory.ThetaConst.map_val_eq (hR : Odd R) {S₁ S₂ T : Type} [CommRing S₁] [Algebra c.F S₁] [CommRing S₂] [Algebra c.F S₂]
    [CommRing T] [Algebra c.F T] (ψ₁ : S₁ →ₐ[c.F] T) (ψ₂ : S₂ →ₐ[c.F] T) {y₁ : FrPt Xo c S₁} {y₂ : FrPt Xo c S₂}
    {z : FrPt Xo c T} (h₁ : FrMap ψ₁ y₁ z) (h₂ : FrMap ψ₂ y₂ z)
    {ev₁ : LatMod Dw (R ^ 4) → (ptO Xo y₁.x ⟶ Xo.univ.t.G)} {w₁ : LatMod Dw (R ^ 4) → S₁}
    {ev₂ : LatMod Dw (R ^ 4) → (ptO Xo y₂.x ⟶ Xo.univ.t.G)} {w₂ : LatMod Dw (R ^ 4) → S₂}
    (hev₁ : IsLevOf Xo c (R ^ 4) y₁.x ev₁) (hw₁ : ∀ q, IsNullVal Xo c (R ^ 2) y₁ (ev₁ q) (w₁ q))
    (hev₂ : IsLevOf Xo c (R ^ 4) y₂.x ev₂) (hw₂ : ∀ q, IsNullVal Xo c (R ^ 2) y₂ (ev₂ q) (w₂ q)) :
    ψ₁ (tauExpr cf x w₁) = ψ₂ (tauExpr cf x w₂) := by sorry
