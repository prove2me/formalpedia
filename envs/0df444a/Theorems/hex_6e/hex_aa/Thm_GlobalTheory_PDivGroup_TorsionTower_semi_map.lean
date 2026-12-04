-- Prove2me | Theorems.hex_6e.hex_aa.Thm_GlobalTheory_PDivGroup_TorsionTower_semi_map
-- name    : GlobalTheory.PDivGroup.TorsionTower.semi_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:03.530942+00:00
-- url     : https://prove2.me/theorems/6eaad48d-6837-5c16-9635-2c771e064c34
-- title:
--   Torsion Tower: semi map
-- statement:
--   The Torsion Tower construction uses the semi map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsionTowersOfDivisibleGroup.lean#L406-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsionTowersOfDivisibleGroup.lean#L406-L422

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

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
  CartesianMonoidalCategory MonObj TensorProduct Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent OAct IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open ReciprocityTheory.ChartRestriction.G.Semi (Gm)
open GlobalTheory.DeRham (spOver spOver_comp GrpMor)
open GlobalTheory.Cris (dp0)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} {O O' O'' : Type} [CommRing O] [CommRing O'] [CommRing O'']
open GlobalTheory.PDivGroup.TorsionTower
variable {G H K : PDivGroup p O} {A A₁ A₂ : Over (Sp O)} [GrpObj A] [GrpObj A₁] [GrpObj A₂]
variable (t : G.TorsionTower A) (t₁ : H.TorsionTower A₁) (t₂ : K.TorsionTower A₂)

theorem GlobalTheory.PDivGroup.TorsionTower.semi_map {σ : O →+* O'} {G' H' : PDivGroup p O'} {A' A₁' : Over (Sp O')} [GrpObj A']
    [GrpObj A₁'] (t' : G'.TorsionTower A') (t₁' : H'.TorsionTower A₁') {φ : A'.left ⟶ A.left}
    {φ₁ : A₁'.left ⟶ A₁.left} {s : SemiHom σ G' G} {s₁ : SemiHom σ H' H}
    (h : ∀ n, spMap (s.app n).toRingHom ≫ (t.y n).left = (t'.y n).left ≫ φ)
    (h₁ : ∀ n, spMap (s₁.app n).toRingHom ≫ (t₁.y n).left = (t₁'.y n).left ≫ φ₁)
    (f : A ⟶ A₁) (f' : A' ⟶ A₁') [IsMonHom f] [IsMonHom f'] (e : φ ≫ f.left = f'.left ≫ φ₁)
    (n : ℕ) (a : H.A n) :
    s.app n ((t.map t₁ f).app n a) = (t'.map t₁' f').app n (s₁.app n a) := by sorry
