-- Prove2me | Theorems.hex_a8.hex_ad.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_mom_sum_smul
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.mom_sum_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:15:59.170271+00:00
-- url     : https://prove2.me/theorems/a8adb5d3-821a-5bd8-a828-59791741b56f
-- title:
--   CA: mom sum smul
-- statement:
--   The CA construction uses the mom sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L212-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvg.lean#L212-L221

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

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.mom_sum_smul {c : ℝ} (hc : 0 < c) (S : Finset ((Fin m × Fin n × Bool) →₀ ℕ)) (a : _ → ℂ)
    (M : ((Fin m × Fin n × Bool) →₀ ℕ) → PX m n) :
    mom c (∑ s ∈ S, a s • M s) = ∑ s ∈ S, a s * mom c (M s) := by sorry
