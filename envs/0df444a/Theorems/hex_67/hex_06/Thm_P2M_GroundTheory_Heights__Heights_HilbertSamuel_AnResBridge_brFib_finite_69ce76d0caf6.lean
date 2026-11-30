-- Prove2me | Theorems.hex_67.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFib_finite_69ce76d0caf6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFib_finite_69ce76d0caf6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:02.919994+00:00
-- url     : https://prove2.me/theorems/67067eb7-21cf-5674-a035-9b570530e32a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Fib finite 69ce76d0caf6: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Fib finite 69ce76d0caf6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Fib finite 69ce76d0caf6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge br Fib finite 69ce76d0caf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeProj.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeProj.lean#L79-L86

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFib_finite_69ce76d0caf6 (hP : IsArithVar P (e + 1)) (hΨ : IsGoodProj P Ψ) (y : Fin e → ℂ) :
    (brQ R Ψ ⁻¹' {y} \ brBad R Ψ).Finite := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«brFib_finite» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_brFib_finite_69ce76d0caf6
