-- Prove2me | Theorems.hex_ad.hex_64.Thm_GlobalTheory_ExpansionLinear_secLin_comb
-- name    : GlobalTheory.ExpansionLinear.secLin_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T06:51:30.015153+00:00
-- url     : https://prove2.me/theorems/ad64f0b3-6ed6-5f7c-b7dd-2fb2e7d2aabf
-- title:
--   Expansion Linear: sec Lin comb
-- statement:
--   The Expansion Linear construction uses the sec Lin comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpandsFSum.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExpandsFSum.lean#L62-L74

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ExpansionLinear
variable {X Y Y' : Scheme.{0}}

theorem GlobalTheory.ExpansionLinear.secLin_comb (L : LB X) {K₁ K₂ : Type} [Fintype K₁] [Fintype K₂]
    (φ₁ : K₁ → (Y' ⟶ X)) (ε₁ : K₁ → ℤ) (φ₂ : K₂ → (Y ⟶ X)) (ε₂ : K₂ → ℤ) (h : Y' ⟶ Y)
    {I : Type} [Fintype I] (a : I → Γ(Y', ⊤)) (s : I → LB.Sec (LB.LinComb L φ₁ ε₁))
    (s₀ : LB.Sec (LB.LinComb L φ₁ ε₁)) (h₀ : ∀ j, s₀.f j = ∑ l, resTop _ (a l) * (s l).f j)
    {m : I → ℕ} (σ : ∀ l, Fin (m l) → LB.Sec (LB.LinComb L φ₂ ε₂)) (c : ∀ l, Fin (m l) → Γ(Y', ⊤))
    (H : ∀ l, GeneratorPullback.SecLin L φ₁ ε₁ (s l) φ₂ ε₂ (σ l) h (c l)) {N : ℕ} (e : Fin N ≃ Σ l, Fin (m l))
    (c' : Fin N → Γ(Y', ⊤)) (hc' : ∀ i, c' i = a (e i).1 * c (e i).1 (e i).2) :
    GeneratorPullback.SecLin L φ₁ ε₁ s₀ φ₂ ε₂ (fun i => σ (e i).1 (e i).2) h c' := by sorry
