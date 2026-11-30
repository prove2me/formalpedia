-- Prove2me | Theorems.hex_7f.hex_53.Thm_GlobalTheory_genDirichlet_hasSum_iteratedDeriv
-- name    : GlobalTheory.genDirichlet_hasSum_iteratedDeriv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:38.377807+00:00
-- url     : https://prove2.me/theorems/7f5326e3-7ec9-409b-a360-2c64d4431570
-- title:
--   Global Theory: gen Dirichlet has Sum iterated Deriv
-- statement:
--   The Global Theory construction uses the gen Dirichlet has Sum iterated Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenDirichletHasSumIteratedDeriv.lean#L63-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenDirichletHasSumIteratedDeriv.lean#L63-L105

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory

theorem GlobalTheory.genDirichlet_hasSum_iteratedDeriv {ι : Type} (b μ : ι → ℝ) (F : ℂ → ℂ)
    (hb : ∀ j, 0 ≤ b j) (hμ : ∀ j, 0 ≤ μ j) (t : ℝ)
    (h : ∀ s : ℂ, t < s.re → HasSum (fun j => (b j : ℂ) * Complex.exp (-(μ j : ℂ) * s)) (F s))
    (n : ℕ) (s : ℂ) (hs : t < s.re) :
    HasSum (fun j => (b j : ℂ) * (-(μ j : ℂ)) ^ n * Complex.exp (-(μ j : ℂ) * s))
      (iteratedDeriv n F s) := by sorry
