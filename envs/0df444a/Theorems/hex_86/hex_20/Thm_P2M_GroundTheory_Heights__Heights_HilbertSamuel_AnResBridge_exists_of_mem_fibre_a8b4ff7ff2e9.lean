-- Prove2me | Theorems.hex_86.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_of_mem_fibre_a8b4ff7ff2e9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_of_mem_fibre_a8b4ff7ff2e9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:16:11.883233+00:00
-- url     : https://prove2.me/theorems/8620e863-11bc-5569-9d37-f18a93c51f5f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists of mem fibre a8b4ff7ff2e9: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists of mem fibre a8b4ff7ff2e9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists of mem fibre a8b4ff7ff2e9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists of mem fibre a8b4ff7ff2e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeProj.lean#L88-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeProj.lean#L88-L106

import Mathlib
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_30.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgePot
import Definitions.hex_7f.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
variable (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_of_mem_fibre_a8b4ff7ff2e9 {y : Fin e → ℂ} {w : ((k : K) → ι k) → ℂ} (hw : w ∈ fibre P Ψ y)
    (hy : ¬ ∃ z ∈ mcPts P, z ∈ mcPts J ∧ Ψ (segre z) = Fin.cons 1 y) :
    ∃ x, R.lift x x ∉ mcPts J ∧ Ψ (segre (R.lift x x)) 0 ≠ 0 ∧ brQ R Ψ x = y ∧ brW R Ψ x = w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«exists_of_mem_fibre» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_of_mem_fibre_a8b4ff7ff2e9
