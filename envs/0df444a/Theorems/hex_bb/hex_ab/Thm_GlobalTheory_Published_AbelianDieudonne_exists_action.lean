-- Prove2me | Theorems.hex_bb.hex_ab.Thm_GlobalTheory_Published_AbelianDieudonne_exists_action
-- name    : GlobalTheory.Published.AbelianDieudonne.exists_action
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:56:52.749683+00:00
-- url     : https://prove2.me/theorems/bbab2093-8162-5fc9-a2c4-eb7106312141
-- title:
--   Abelian Dieudonne: exists action
-- statement:
--   The Abelian Dieudonne construction uses the exists action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/AbelianDieudonne.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/AbelianDieudonne.lean#L47-L78

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_11.hex_da.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDieudonne_9622566a57ac6dcb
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
open CategoryTheory AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AbelianDieudonne

theorem GlobalTheory.Published.AbelianDieudonne.exists_action (H : AbelianDieudonne) (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] {A : Over (Sp k)} [GrpObj A] {g : ℕ} (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {O : Type} [CommRing O] (a : OAct O A) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module (WittVector p k) M)
      (ρ : O →+* Module.End (WittVector p k) M)
      (F : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M)
      (red : M →ₛₗ[(WittVector.constantCoeff : WittVector p k →+* k)] HdR A),
      Module.Free (WittVector p k) M ∧ Module.Finite (WittVector p k) M ∧
      Module.finrank (WittVector p k) M = 2 * g ∧ Function.Injective F ∧
      (∀ x m, ρ x (F m) = F (ρ x m)) ∧ Function.Surjective red ∧
      (∀ m, red m = 0 ↔ ∃ n, m = p • n) ∧
      ∀ x m, red (ρ x m) = act (dp0 k) (𝟙 _) a x (red m) := by sorry
