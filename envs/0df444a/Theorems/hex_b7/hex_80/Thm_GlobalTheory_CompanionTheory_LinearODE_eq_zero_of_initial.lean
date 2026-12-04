-- Prove2me | Theorems.hex_b7.hex_80.Thm_GlobalTheory_CompanionTheory_LinearODE_eq_zero_of_initial
-- name    : GlobalTheory.CompanionTheory.LinearODE.eq_zero_of_initial
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:23:12.136371+00:00
-- url     : https://prove2.me/theorems/b7804bfa-63b5-5042-9f0e-0e0bbbb70c88
-- title:
--   Linear ODE: eq zero of initial
-- statement:
--   The Linear ODE construction uses the eq zero of initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L77-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearOdeValueDeterminedByShifts.lean#L77-L92

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_CuspInvariantsFinite_CuspInvFin
import Definitions.hex_43.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearOdeValueDeterminedByShifts
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearODE

theorem GlobalTheory.CompanionTheory.LinearODE.eq_zero_of_initial {p : Polynomial ℂ} (hp : p.Monic) {F : ℕ → ℝ → ℂ}
    (hF : ∀ (k : ℕ) (s : ℝ), HasDerivAt (F k) (F (k + 1) s) s)
    (hrel : ∀ s : ℝ, ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * F k s = 0)
    (h0 : ∀ k < p.natDegree, F k 0 = 0) : ∀ k, F k = 0 := by sorry
