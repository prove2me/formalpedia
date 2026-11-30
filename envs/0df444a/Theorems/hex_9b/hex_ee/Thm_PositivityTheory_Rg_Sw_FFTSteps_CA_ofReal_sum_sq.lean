-- Prove2me | Theorems.hex_9b.hex_ee.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_ofReal_sum_sq
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.ofReal_sum_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:16:19.292313+00:00
-- url     : https://prove2.me/theorems/9bee9bb1-75ac-531b-a732-0ce6e11b9d01
-- title:
--   CA: of Real sum sq
-- statement:
--   The CA construction uses the of Real sum sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L66-L70

import Mathlib
import Definitions.hex_c4.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_AssemblyAlt
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MvPolynomial
open scoped Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.FFTSteps PositivityTheory.Rg.Sw.FFTSteps.CA
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.ofReal_sum_sq (z : Fin m → ℂ) : ((∑ a, ‖z a‖ ^ 2 : ℝ) : ℂ) = star z ⬝ᵥ z := by sorry
