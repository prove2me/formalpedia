-- Prove2me | Theorems.hex_58.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_eval_eq_of_aeval_eq_1ae4f5b22c5d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_eval_eq_of_aeval_eq_1ae4f5b22c5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:18.176642+00:00
-- url     : https://prove2.me/theorems/587c5fac-4076-5ba1-964a-10f99d2a58e0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono eval eq of aeval eq 1ae4f5b22c5d: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono eval eq of aeval eq 1ae4f5b22c5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono eval eq of aeval eq 1ae4f5b22c5d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono eval eq of aeval eq 1ae4f5b22c5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L37-L47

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_eval_eq_of_aeval_eq_1ae4f5b22c5d {y : (Σ k, ι k) → Ω} {d : K → ℕ} {g g' : MRing ι}
    (hg : IsMultiHomog g d) (hg' : IsMultiHomog g' d) (he : aeval y g = aeval y g')
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal y)) :
    eval z (map (Int.castRingHom ℂ) g) = eval z (map (Int.castRingHom ℂ) g') := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«eval_eq_of_aeval_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_eval_eq_of_aeval_eq_1ae4f5b22c5d
