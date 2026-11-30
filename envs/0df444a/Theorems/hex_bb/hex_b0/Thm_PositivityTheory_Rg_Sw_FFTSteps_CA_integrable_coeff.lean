-- Prove2me | Theorems.hex_bb.hex_b0.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_integrable_coeff
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_coeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:39:44.343641+00:00
-- url     : https://prove2.me/theorems/bbb03172-a53a-58d3-a847-7ec80a71ef39
-- title:
--   CA: integrable coeff
-- statement:
--   The CA construction uses the integrable coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L156-L158

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_fb.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvgA
import Definitions.hex_ae.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_CycAvg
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
variable (ε : Fin m → Bool)

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.integrable_coeff (P : PX m n) (t) : Integrable (fun k => coeff t (subR (gK ε k) P)) (Formalism.REAL.muK ε) := by sorry
