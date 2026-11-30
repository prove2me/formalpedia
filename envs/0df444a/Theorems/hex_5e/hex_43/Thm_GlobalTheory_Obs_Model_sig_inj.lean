-- Prove2me | Theorems.hex_5e.hex_43.Thm_GlobalTheory_Obs_Model_sig_inj
-- name    : GlobalTheory.Obs.Model.sig_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:27:12.160377+00:00
-- url     : https://prove2.me/theorems/5e433586-7cf2-5b55-aa52-ee8a40312a0d
-- title:
--   Model: sig inj
-- statement:
--   The Model construction uses the sig inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L127-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsIsOb1NeZero.lean#L127-L164

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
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
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Obs GlobalTheory.Obs.Model
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀} {R₁ : Type} [CommRing R₁] [Algebra R₀ R₁]

theorem GlobalTheory.Obs.Model.sig_inj (α : Aug I π R₁) {B B₀ : Type} [CommRing B] [Algebra R B] [Module.Flat R B] [CommRing B₀]
    [Algebra R₀ B₀] (p : B →+* B₀) (semi : SemiHom π p) (surj : Function.Surjective p) {σ : R₁ ⊗[R₀] B₀ →+ B}
    (hσ : α.IsSig p σ) {y : R₁ ⊗[R₀] B₀} (hy : α.KerQ y) (h0 : σ y = 0) : y = 0 := by sorry
