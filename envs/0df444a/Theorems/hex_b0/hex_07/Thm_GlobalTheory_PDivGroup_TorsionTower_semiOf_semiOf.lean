-- Prove2me | Theorems.hex_b0.hex_07.Thm_GlobalTheory_PDivGroup_TorsionTower_semiOf_semiOf
-- name    : GlobalTheory.PDivGroup.TorsionTower.semiOf_semiOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T05:36:50.831606+00:00
-- url     : https://prove2.me/theorems/b0073cb3-d357-5228-9d3c-1fb48f2ec100
-- title:
--   Torsion Tower: semi Of semi Of
-- statement:
--   The Torsion Tower construction uses the semi Of semi Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsionTowersOfDivisibleGroup.lean#L331-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorsionTowersOfDivisibleGroup.lean#L331-L339

import Mathlib
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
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
variable {R R' : Type} [CommRing R] [CommRing R'] {I : Ideal R} {I' : Ideal R'}
  {κ : DividedPowers I} {κ' : DividedPowers I'} {u : Sp O ⟶ Sp R} {u' : Sp O' ⟶ Sp R'}
  {ρ : R →+* R'} {σ : O →+* O'} {G' : PDivGroup p O'} {A' : Over (Sp O')} [GrpObj A']
  {φ : A'.left ⟶ A.left} (t' : G'.TorsionTower A') (t : G.TorsionTower A)

theorem GlobalTheory.PDivGroup.TorsionTower.semiOf_semiOf {τ : O' →+* O''} {υ : O →+* O''} {G'' : PDivGroup p O''}
    {A'' : Over (Sp O'')} [GrpObj A''] {ψ : A''.left ⟶ A'.left} (t'' : G''.TorsionTower A'')
    {s : SemiHom σ G' G} {s' : SemiHom τ G'' G'} {s'' : SemiHom υ G'' G}
    (h : ∀ n, spMap (s.app n).toRingHom ≫ (t.y n).left = (t'.y n).left ≫ φ)
    (h' : ∀ n, spMap (s'.app n).toRingHom ≫ (t'.y n).left = (t''.y n).left ≫ ψ)
    (h'' : ∀ n, spMap (s''.app n).toRingHom ≫ (t.y n).left = (t''.y n).left ≫ ψ ≫ φ)
    (n : ℕ) (a : G.A n) : s''.app n a = s'.app n (s.app n a) := by sorry
