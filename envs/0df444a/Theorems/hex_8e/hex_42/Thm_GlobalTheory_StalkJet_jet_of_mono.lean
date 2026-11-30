-- Prove2me | Theorems.hex_8e.hex_42.Thm_GlobalTheory_StalkJet_jet_of_mono
-- name    : GlobalTheory.StalkJet.jet_of_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:07:24.149596+00:00
-- url     : https://prove2.me/theorems/8e426a8f-1006-45b2-8066-a7de884d4f7d
-- title:
--   Stalk Jet: jet of mono
-- statement:
--   The Stalk Jet construction uses the jet of mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsLocalRingOfAug.lean#L50-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnramifiedDepth/IsLocalRingOfAug.lean#L50-L120

import Mathlib
import Definitions.hex_8c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TopLeAlgOverHom
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AddCurve
open GlobalTheory GlobalTheory.StalkJet
variable {k : Type} [Field k]

theorem GlobalTheory.StalkJet.jet_of_mono {B : Over (Sp k)} [GrpObj B] [Smooth B.hom] {κ : Type} {m : ℕ}
    (x : algOver k (JetR k κ m) ⟶ B) (h0 : algOverHom (jetZeroR k κ m) ≫ x = 1)
    (hu : ∀ (κ' : Type) (y : algOver k (JetR k κ' m) ⟶ B), algOverHom (jetZeroR k κ' m) ≫ y = 1 →
      ∃! ψ : JetR k κ m →ₐ[k] JetR k κ' m, (∀ j, jetZeroR k κ' m (ψ (zR m j)) = 0) ∧ y = algOverHom ψ ≫ x)
    {O : Type} [CommRing O] [Algebra k O] (s : algOver k O ⟶ B) [Mono s.left]
    (ε : O →ₐ[k] k) (hε : algOverHom ε ≫ s = 1) (τ : O →ₐ[k] JetR k κ m) (hτ : algOverHom τ ≫ s = x) :
    Function.Surjective τ ∧ ∀ a, τ a = 0 ↔ a ∈ RingHom.ker ε ^ (m + 1) := by sorry
