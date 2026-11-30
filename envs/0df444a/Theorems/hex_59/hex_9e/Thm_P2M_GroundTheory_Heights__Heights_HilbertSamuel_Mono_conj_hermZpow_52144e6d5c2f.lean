-- Prove2me | Theorems.hex_59.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_hermZpow_52144e6d5c2f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_hermZpow_52144e6d5c2f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:17.112532+00:00
-- url     : https://prove2.me/theorems/599e727f-ae97-5306-9ee4-aae36b1cd17e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj herm Zpow 52144e6d5c2f: P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj herm Zpow 52144e6d5c2f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj herm Zpow 52144e6d5c2f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Mono conj herm Zpow 52144e6d5c2f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L214-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SmallSectionCountLeOfInjOn.lean#L214-L217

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_hermZpow_52144e6d5c2f {M : HermLine ι} (h : IsConjInvariantH M) (a : ℕ) :
    IsConjInvariantH (Inter.hermZpow M a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Mono».«conj_hermZpow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Mono_conj_hermZpow_52144e6d5c2f
