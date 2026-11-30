-- Prove2me | Theorems.hex_b0.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_hHat0_equiv_0d7fc2f4b6d9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_hHat0_equiv_0d7fc2f4b6d9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:23:00.201517+00:00
-- url     : https://prove2.me/theorems/b02315bb-0b8a-5759-a947-b4edd6fdca96
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel h Hat0 equiv 0d7fc2f4b6d9: P2 M Ground Theory Heights  Heights Hilbert Samuel h Hat0 equiv 0d7fc2f4b6d9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel h Hat0 equiv 0d7fc2f4b6d9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel h Hat0 equiv 0d7fc2f4b6d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L74-L76

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_2c.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IsConeAnalyticSubset
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_hHat0_equiv_0d7fc2f4b6d9 (y : (Σ k, ι k) → Ω) (A : HermLine ι) (n : ℕ) :
    IndefiniteRowSideFullHecke.HilbertSamuel.hHat0 y A n = smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«hHat0».«equiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_hHat0_equiv_0d7fc2f4b6d9
