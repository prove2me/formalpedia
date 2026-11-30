-- Prove2me | Theorems.hex_75.hex_45.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithKleiman_trivial_hyps_b6591552c210
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithKleiman_trivial_hyps_b6591552c210
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:41.782127+00:00
-- url     : https://prove2.me/theorems/75455f68-3585-593a-896b-6f7efe587037
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arith Kleiman trivial hyps b6591552c210: P2 M Ground Theory Heights  Heights Hilbert Samuel Arith Kleiman trivial hyps b6591552c210
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arith Kleiman trivial hyps b6591552c210 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arith Kleiman trivial hyps b6591552c210 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PArithKleiman.lean#L15-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PArithKleiman.lean#L15-L37

import Mathlib
import Definitions.hex_56.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArithKleiman
import Definitions.hex_da.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMixedKleiman
import Definitions.hex_e3.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_IsRatSectionOn
import Definitions.hex_ea.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PArithKleiman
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithKleiman_trivial_hyps_b6591552c210 (P P0 : Ideal (MRing ι)) :
    ((constLine (ι := ι) 0).a = fun k => ((0 : K → ℕ) k : ℤ)) ∧ IsSemipositiveRel P0 P (constLine (ι := ι) 0) ∧
      MonomialsBounded P (constLine (ι := ι) 0) 0 ∧ IsConjInvariantH (constLine (ι := ι) 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithKleiman».«trivial_hyps» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithKleiman_trivial_hyps_b6591552c210
