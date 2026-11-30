-- Prove2me | Theorems.hex_9a.hex_15.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_gauss_plane
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_gauss_plane
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:15:58.042483+00:00
-- url     : https://prove2.me/theorems/9a15c1c8-3b85-56cc-94e1-209541dc7659
-- title:
--   CA: integrable gauss plane
-- statement:
--   The CA construction uses the integrable gauss plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L211-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L211-L215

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

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_gauss_plane {b : ℝ} (hb : 0 < b) : Integrable (fun z : ℂ => Real.exp (-(b * ‖z‖ ^ 2))) := by sorry
