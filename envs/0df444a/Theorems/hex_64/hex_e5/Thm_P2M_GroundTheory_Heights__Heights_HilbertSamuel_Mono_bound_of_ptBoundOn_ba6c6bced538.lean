-- Prove2me | Theorems.hex_64.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_bound_of_ptBoundOn_ba6c6bced538
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_bound_of_ptBoundOn_ba6c6bced538
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:49.500804+00:00
-- url     : https://prove2.me/theorems/64e52141-e9db-5743-9e89-a50dfac1ee14
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono bound of pt Bound On ba6c6bced538: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono bound of pt Bound On ba6c6bced538
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono bound of pt Bound On ba6c6bced538 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono bound of pt Bound On ba6c6bced538 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L49-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L49-L122

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_e3.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLocalRep
import Definitions.hex_68.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantShift
import Definitions.hex_b5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmAExpand
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Mono
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_bound_of_ptBoundOn_ba6c6bced538 (hLR : LocalRep.Statement) {y : (Σ k, ι k) → Ω} {M L : HermLine ι} {n : ℕ}
    {U : Set ((Σ k, ι k) → ℂ)} {c : ℝ} {f f' : Ω}
    (hL : IsSmoothHerm L) (hf : f ∈ chartLat y M.a n) (hf' : f' ∈ chartLat y L.a n)
    (hsm : IsSmallH (mCoordIdeal y) y M n f)
    (hU : mcPts (mCoordIdeal y) ⊆ closure (U ∩ mcPts (mCoordIdeal y)))
    (hb : PtBoundOn y M L n (U ∩ mcPts (mCoordIdeal y)) c f f') (hc : 0 ≤ c) :
    ∀ (dg dh : K → ℕ) (g h : MRing ι) (z : (Σ k, ι k) → ℂ),
      IsMultiHomog g dg → IsMultiHomog h dh → (∀ k, (dg k : ℤ) = dh k + n * L.a k) →
      aeval y g = f' * aeval y h → z ∈ mcPts (mCoordIdeal y) →
      ‖eval z (map (Int.castRingHom ℂ) g)‖ ≤ c * (‖eval z (map (Int.castRingHom ℂ) h)‖ * L.h z ^ n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«bound_of_ptBoundOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_bound_of_ptBoundOn_ba6c6bced538
