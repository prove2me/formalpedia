-- Prove2me | Theorems.hex_ad.hex_85.Thm_GlobalTheory_PolFan_StarFan_isPolyFan_star
-- name    : GlobalTheory.PolFan.StarFan.isPolyFan_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:52:49.767482+00:00
-- url     : https://prove2.me/theorems/ad858be9-04c1-598c-ba47-07a9c7834887
-- title:
--   Star Fan: is Poly Fan star
-- statement:
--   The Star Fan construction uses the is Poly Fan star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPolyFanOfStarSubdivisionCells.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPolyFanOfStarSubdivisionCells.lean#L23-L35

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_67.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuperadditiveOfCellsCoverConeStatement
import Definitions.hex_88.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellsFiniteCoverUpToAutStatement
import Definitions.hex_c5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyFanOfStarSubdivisionCells
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarFan

theorem GlobalTheory.PolFan.StarFan.isPolyFan_star : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ w ψ' : InvFun (𝓞 E)), IsPolyFan H.bar q ψ → IsCentreSet H.bar q ψ w → IsStarOf H.bar q ψ w ψ' → (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → ∃ n : ℤ, ψ'.evalZ β = n) → (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → β ≠ 0 → 0 < ψ'.evalZ β) → IsPolyFan H.bar q ψ' := by sorry
