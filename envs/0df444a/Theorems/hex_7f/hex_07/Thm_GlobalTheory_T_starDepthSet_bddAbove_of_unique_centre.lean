-- Prove2me | Theorems.hex_7f.hex_07.Thm_GlobalTheory_T_starDepthSet_bddAbove_of_unique_centre
-- name    : GlobalTheory.T.starDepthSet_bddAbove_of_unique_centre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:39:19.818363+00:00
-- url     : https://prove2.me/theorems/7f0796fa-ae53-5851-b9f3-fc09224c95ec
-- title:
--   T: star Depth Set bdd Above of unique centre
-- statement:
--   The T construction uses the star Depth Set bdd Above of unique centre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthSetBddAboveOfUniqueCentreStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarDepthSetBddAboveOfUniqueCentreStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentre
import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentreStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.starDepthSet_bddAbove_of_unique_centre : ∀ (O : Type) [CommRing O] (bar : O → O) (ψ w : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (v : LinearMap.BilinForm ℤ X), IsCell bar ψ γ → B ∈ rcone γ → v ∈ balForms bar X → (∀ y, 0 ≤ v y y) → v ≠ 0 → (∀ v' ∈ balForms bar X, (∀ y, 0 ≤ v' y y) → w.evalZ v' = 1 → InRCone γ v' → v' = v) → ∀ (n : ℕ) (π : (Fin n → O) →ₗ[O] X), Function.Surjective π → BddAbove (depthSet bar ψ w n (fun a b => B (π a) (π b))) := by sorry
