-- Prove2me | Theorems.hex_58.hex_4b.Thm_GlobalTheory_PolFan_descend_rcone
-- name    : GlobalTheory.PolFan.descend_rcone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:10:00.070487+00:00
-- url     : https://prove2.me/theorems/584bc9e1-3fcc-59d0-8cf7-ca9135a39a7a
-- title:
--   Pol Fan: descend rcone
-- statement:
--   The Pol Fan construction uses the descend rcone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L101-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemStarDepthSetThroughRadicalFreePresentation.lean#L101-L111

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
variable {X : Type} [AddCommGroup X] {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}

theorem GlobalTheory.PolFan.descend_rcone {X₁ F' : Type} [AddCommGroup X₁] [FunLike F' X X₁] [AddMonoidHomClass F' X X₁] (q : F')
    (hq : Function.Surjective q) {k : ℕ} (s : Fin k ↪ Fin m) (γ₁ : Fin k → LinearMap.BilinForm ℤ X₁)
    (hγ₁ : ∀ j a b, γ₁ j (q a) (q b) = γ (s j) a b) {c : Fin m → ℝ} (hcs : ∀ i, c i ≠ 0 → ∃ j, s j = i)
    {G₁ : X₁ →ₗ[ℤ] X₁ →ₗ[ℤ] ℝ} (hG : ∀ a b, G₁ (q a) (q b) = (∑ i, c i • toReal (γ i)) a b) :
    G₁ = ∑ j, c (s j) • toReal (γ₁ j) := by sorry
