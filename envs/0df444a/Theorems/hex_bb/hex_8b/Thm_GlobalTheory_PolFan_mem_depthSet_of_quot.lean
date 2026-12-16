-- Prove2me | Theorems.hex_bb.hex_8b.Thm_GlobalTheory_PolFan_mem_depthSet_of_quot
-- name    : GlobalTheory.PolFan.mem_depthSet_of_quot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:13:59.30788+00:00
-- url     : https://prove2.me/theorems/bb8b2137-9647-570d-b9ee-07ec369476bd
-- title:
--   Pol Fan: mem depth Set of quot
-- statement:
--   The Pol Fan construction uses the mem depth Set of quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L132-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L132-L228

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_d7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStarDepthSetThroughRadicalFreePresentation
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
variable {O : Type} [CommRing O] {bar : O → O} {ψ w : InvFun O}

theorem GlobalTheory.PolFan.mem_depthSet_of_quot {X X₁ : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
    [AddCommGroup X₁] [Module O X₁] [Module.Finite O X₁] (q : X →ₗ[O] X₁) (hq : Function.Surjective q)
    {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X} {B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ} {v : LinearMap.BilinForm ℤ X} {t : ℝ}
    (hγ : IsCell bar ψ γ) (hB : B ∈ rcone γ) (hv : v ∈ balForms bar X) (hvn : ∀ y, 0 ≤ v y y)
    (hvw : w.evalZ v = 1) (hvc : InRCone γ v) (ht : 0 < t) (hBt : B - t • toReal v ∈ rcone γ)
    (hq0 : ∀ x, q x = 0 ↔ ∀ y, B x y = 0) {n : ℕ} {π : (Fin n → O) →ₗ[O] X} (hπ : Function.Surjective π) :
    t ∈ depthSet bar ψ w n (fun a b => B (π a) (π b)) := by sorry
