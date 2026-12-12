-- Prove2me | Theorems.hex_8e.hex_d5.Thm_GlobalTheory_ConeGrow_apply_eq_of_toReal
-- name    : GlobalTheory.ConeGrow.apply_eq_of_toReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T07:23:19.358711+00:00
-- url     : https://prove2.me/theorems/8ed574fa-6e5d-5074-b750-1cd70ff7acb7
-- title:
--   Cone Grow: apply eq of to Real
-- statement:
--   The Cone Grow construction uses the apply eq of to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean#L22-L31

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ConeGrow
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m : ℕ}
omit [Module O X] [Module.Finite O X]

theorem GlobalTheory.ConeGrow.apply_eq_of_toReal {L : Type} [AddCommGroup L] {j : L →ₗ[ℤ] LinearMap.BilinForm ℤ X}
    (hj : Function.Injective j) (ℓ : L →ₗ[ℤ] ℤ) {β : L} {γ : Fin m → L} {c : Fin m → ℝ}
    (h : toReal (j β) = ∑ i, c i • toReal (j (γ i))) : (ℓ β : ℝ) = ∑ i, c i * ℓ (γ i) := by sorry
