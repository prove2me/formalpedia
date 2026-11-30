-- Prove2me | Theorems.hex_b4.hex_30.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_sum_sq_mulVec
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.sum_sq_mulVec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:18:12.187134+00:00
-- url     : https://prove2.me/theorems/b4304c74-de44-575d-928e-a4116ee72b5b
-- title:
--   CA: sum sq mul Vec
-- statement:
--   The CA construction uses the sum sq mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L72-L77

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

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.sum_sq_mulVec (u : Matrix (Fin m) (Fin m) ℂ) (hu : uᴴ * u = 1) (z : Fin m → ℂ) :
    ∑ a, ‖(u *ᵥ z) a‖ ^ 2 = ∑ a, ‖z a‖ ^ 2 := by sorry
