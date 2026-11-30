-- Prove2me | Theorems.hex_c9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupLE_equiv_8de5d142ec8f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupLE_equiv_8de5d142ec8f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:00.525494+00:00
-- url     : https://prove2.me/theorems/c934157c-bf21-555d-8048-daa2008aac65
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sup LE equiv 8de5d142ec8f: P2 M Ground Theory Heights  Heights Hilbert Samuel Sup LE equiv 8de5d142ec8f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sup LE equiv 8de5d142ec8f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sup LE equiv 8de5d142ec8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L38-L42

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupLE_equiv_8de5d142ec8f (P : Ideal (MRing ι)) (y : (Σ k, ι k) → Ω) (A : HermLine ι) (τ : ℕ) (c : ℝ) (s : Ω) :
    IsBoundedH P y A τ c s ↔
      IndefiniteRowSideFullHecke.HilbertSamuel.SupLE P y (IndefiniteRowSideFullHecke.HilbertSamuel.hpow A τ).a (IndefiniteRowSideFullHecke.HilbertSamuel.hpow A τ).h c s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SupLE».«equiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupLE_equiv_8de5d142ec8f
