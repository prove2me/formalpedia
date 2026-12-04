-- Prove2me | Theorems.hex_ca.hex_7e.Thm_GlobalTheory_ConstThetaSections_exists_sum_sub_mem
-- name    : GlobalTheory.ConstThetaSections.exists_sum_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:20:01.488433+00:00
-- url     : https://prove2.me/theorems/ca7e0476-8354-51d1-ad8a-b4956294ebb0
-- title:
--   Const Theta Sections: exists sum sub mem
-- statement:
--   The Const Theta Sections construction uses the exists sum sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L175-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValFeTranslate.lean#L175-L193

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ConstThetaSections

theorem GlobalTheory.ConstThetaSections.exists_sum_sub_mem {S T : Type} {i : S → T} (hi : Function.Injective i) {n : S → ℕ} {c : S → ℂ}
    {h : T → ℂ⟦X⟧} (h₁ : ∀ mu, h (i mu) = PowerSeries.X ^ n mu * PowerSeries.C (c mu)) (h₂ : ∀ x, (∀ mu, i mu ≠ x) → h x = 0)
    {L : ℕ → Finset S} (hL : ∀ k mu, mu ∈ L k ↔ n mu = k) (e : ℕ) (F : Finset T) :
    ∃ F', F ⊆ F' ∧ (PowerSeries.X : ℂ⟦X⟧) ^ e ∣ ∑ x ∈ F', h x - PowerSeries.mk fun k => ∑ mu ∈ L k, c mu := by sorry
