-- Prove2me | Theorems.hex_be.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_sheetDensity_add_const_42e41ebf4bc6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_sheetDensity_add_const_42e41ebf4bc6
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:20:54.034152+00:00
-- url     : https://prove2.me/theorems/bec78b54-2848-54a8-bec1-60312c8b6f4f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift sheet Density add const 42e41ebf4bc6: P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift sheet Density add const 42e41e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift sheet Density add const 42e41ebf4bc6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Constant Shift sheet Density add const 42e41ebf4bc6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConstantShift.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConstantShift.lean#L19-L41

import Mathlib
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_dd.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsSemipositiveRelConstShift
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_9b.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConstantShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology MeasureTheory
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ConstantShift
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_sheetDensity_add_const_42e41ebf4bc6 (P : Ideal (MRing ι)) {e : ℕ} {φ φ' : Fin e → ((Σ k, ι k) → ℂ) → ℝ}
    (h : ∀ j, ∃ c : ℝ, ∀ z ∈ mcPts P, φ' j z = φ j z + c)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (g : ((Σ k, ι k) → ℂ) → ℝ)
    (y : Fin e → ℂ) (w : ((k : K) → ι k) → ℂ) :
    sheetDensity P Ψ φ' g y w = sheetDensity P Ψ φ g y w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ConstantShift».«sheetDensity_add_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ConstantShift_sheetDensity_add_const_42e41ebf4bc6
