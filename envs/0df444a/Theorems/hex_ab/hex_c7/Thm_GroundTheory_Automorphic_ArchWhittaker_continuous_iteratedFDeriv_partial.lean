-- Prove2me | Theorems.hex_ab.hex_c7.Thm_GroundTheory_Automorphic_ArchWhittaker_continuous_iteratedFDeriv_partial
-- name    : GroundTheory.Automorphic.ArchWhittaker.continuous_iteratedFDeriv_partial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:44:04.432535+00:00
-- url     : https://prove2.me/theorems/abc7f560-8e8e-560b-bc72-5c4fb28b0ce9
-- title:
--   Arch Whittaker: continuous iterated FDeriv partial
-- statement:
--   The Arch Whittaker construction uses the continuous iterated FDeriv partial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L158-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Weights.lean#L158-L176

import Mathlib
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Definitions.hex_39.hex_eb.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Weights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory intervalIntegral Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep FiltrationCocycleLiftCriterion H)

theorem GroundTheory.Automorphic.ArchWhittaker.continuous_iteratedFDeriv_partial {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Φ : P × ℝ → E'}
    (hΦ : ContDiff ℝ ∞ Φ) (k : ℕ) :
    Continuous (fun p : P × ℝ => iteratedFDeriv ℝ k (fun Y => Φ (Y, p.2)) p.1) := by sorry
