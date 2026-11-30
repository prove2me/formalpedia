-- Prove2me | Theorems.hex_ce.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_of_ptBoundOn_298a5e006f6c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_of_ptBoundOn_298a5e006f6c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:23:42.314966+00:00
-- url     : https://prove2.me/theorems/cea61936-485a-5c87-b16f-6c981050da3d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pt Dominated of pt Bound On 298a5e006f6c: P2 M Ground Theory Heights  Heights Hilbert Samuel Pt Dominated of pt Bound On 298a5e006f6c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pt Dominated of pt Bound On 298a5e006f6c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pt Dominated of pt Bound On 298a5e006f6c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/EvalEqZeroOfAevalEqZero.lean#L52-L59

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_of_ptBoundOn_298a5e006f6c {y : (Σ k, ι k) → Ω} {M L' : HermLine ι} {n : ℕ}
    {U : Set ((Σ k, ι k) → ℂ)} {c : ℝ} {f f' : Ω} (hB : PtBoundOn y M L' n U c f f') :
    ∀ z ∈ U, IndefiniteRowSideFullHecke.HilbertSamuel.PtDominated y (IndefiniteRowSideFullHecke.HilbertSamuel.hpow M n).a
      (IndefiniteRowSideFullHecke.HilbertSamuel.hpow L' n).a (IndefiniteRowSideFullHecke.HilbertSamuel.hpow M n).h (IndefiniteRowSideFullHecke.HilbertSamuel.hpow L' n).h
      c f f' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PtDominated».«of_ptBoundOn» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PtDominated_of_ptBoundOn_298a5e006f6c
