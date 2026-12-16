-- Prove2me | Theorems.hex_6c.hex_d7.Thm_GlobalTheory_PolFan_isStarOf_finite_cover
-- name    : GlobalTheory.PolFan.isStarOf_finite_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:58:56.435023+00:00
-- url     : https://prove2.me/theorems/6cd7c069-abff-570b-9cf9-753fe39e3b46
-- title:
--   Pol Fan: is Star Of finite cover
-- statement:
--   The Pol Fan construction uses the is Star Of finite cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionCellsFiniteCoverUpToAut.lean#L33-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StarSubdivisionCellsFiniteCoverUpToAut.lean#L33-L77

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPointStatement
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellsFiniteCoverUpToAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.isStarOf_finite_cover : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ)
    (ψ w ψ' : InvFun (𝓞 E)), IsPolyFan H.bar q ψ → IsCentreSet H.bar q ψ w → IsStarOf H.bar q ψ w ψ' →
    ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X],
    Module.finrank (𝓞 E) X ≤ q → ∃ S : Set (LinearMap.BilinForm ℤ X), S.Finite ∧ ∀ B ∈ psdCone H.bar X,
      ∃ (e : X ≃ₗ[𝓞 E] X) (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (c : Fin m → ℝ), IsCell H.bar ψ' γ ∧
        (∀ i, γ i ∈ S) ∧ (∀ i, 0 ≤ c i) ∧ pullR e.toLinearMap B = ∑ i, c i • toReal (γ i) := by sorry
