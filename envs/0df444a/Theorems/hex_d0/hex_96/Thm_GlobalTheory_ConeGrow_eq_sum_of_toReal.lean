-- Prove2me | Theorems.hex_d0.hex_96.Thm_GlobalTheory_ConeGrow_eq_sum_of_toReal
-- name    : GlobalTheory.ConeGrow.eq_sum_of_toReal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:50:50.301671+00:00
-- url     : https://prove2.me/theorems/d0968587-85c1-50c8-9db5-c608088cbfe8
-- title:
--   Cone Grow: eq sum of to Real
-- statement:
--   The Cone Grow construction uses the eq sum of to Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean#L46-L51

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

theorem GlobalTheory.ConeGrow.eq_sum_of_toReal {γ : Fin m → LinearMap.BilinForm ℤ X} {β : LinearMap.BilinForm ℤ X} {z : Fin m → ℤ}
    (h : toReal β = ∑ i, (z i : ℝ) • toReal (γ i)) : β = ∑ i, z i • γ i := by sorry
