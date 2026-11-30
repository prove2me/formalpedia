-- Prove2me | Theorems.hex_b1.hex_d7.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_totalDegree_subR
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.totalDegree_subR
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:18:14.412797+00:00
-- url     : https://prove2.me/theorems/b1d7d337-cc2b-5f0d-91bf-f1bb91419593
-- title:
--   CA: total Degree sub R
-- statement:
--   The CA construction uses the total Degree sub R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L38-L51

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

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.totalDegree_subR (u : Matrix (Fin m) (Fin m) ℂ) (P : PX m n) : (subR u P).totalDegree ≤ P.totalDegree := by sorry
