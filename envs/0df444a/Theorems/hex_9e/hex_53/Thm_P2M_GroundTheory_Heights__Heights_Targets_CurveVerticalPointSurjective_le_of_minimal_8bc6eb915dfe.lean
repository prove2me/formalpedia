-- Prove2me | Theorems.hex_9e.hex_53.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_le_of_minimal_8bc6eb915dfe
-- name    : P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_le_of_minimal_8bc6eb915dfe
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:36:18.481309+00:00
-- url     : https://prove2.me/theorems/9e53ccf3-9bd3-5856-833b-63245a93e38b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective le of minimal 8bc6eb915dfe: P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective le of minimal 8bc6eb
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective le of minimal 8bc6eb915dfe construction uses the P2 M Ground Theory Heights  Heights Targets Curve Vertical Point Surjective le of minimal 8bc6eb915dfe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L93-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/MemMCoordIdealIff.lean#L93-L175

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_30.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MemMCoordIdealIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo HilbertSamuel.SectionBounded
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointSurjective
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_le_of_minimal_8bc6eb915dfe {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (hfin : Module.Finite ℤ (curveRing y)) (m : Ideal (curveRing y)) (hm : m.IsMaximal)
    (W Q : Ideal (MRing ι)) (hQ : Q.IsPrime) (hPQ : mCoordIdeal y ≤ Q) (hQW : Q ≤ W)
    (hXc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W)
    (hWB : ∀ {g : MRing ι} {e : K → ℕ} (b : curveRing y), IsMultiHomog g e →
      aeval y g = (b : Ω) * ∏ k, y ⟨k, c k⟩ ^ e k → (g ∈ W ↔ b ∈ m))
    (hWfrac : ∀ {f : MRing ι} {n : K → ℕ}, IsMultiHomog f n → f ∈ W →
      ∃ a' b' : curveRing y, a' ∈ m ∧ b' ∉ m ∧ (b' : Ω) * aeval y f = (a' : Ω) * ∏ k, y ⟨k, c k⟩ ^ n k)
    (hWforms : IsMultiHomogIdeal W) {a b : curveRing y} (ha0 : a ≠ 0) {s : MRing ι} {d : K → ℕ}
    (hs : IsMultiHomog s d) (hsQ : s ∈ Q) (hbx : (b : Ω) * aeval y s = (a : Ω) * ∏ k, y ⟨k, c k⟩ ^ d k) :
    W ≤ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«CurveVerticalPointSurjective».«le_of_minimal» := P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_le_of_minimal_8bc6eb915dfe
