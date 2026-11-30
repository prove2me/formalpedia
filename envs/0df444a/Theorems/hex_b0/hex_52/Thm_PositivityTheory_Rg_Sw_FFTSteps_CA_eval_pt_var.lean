-- Prove2me | Theorems.hex_b0.hex_52.Thm_PositivityTheory_Rg_Sw_FFTSteps_CA_eval_pt_var
-- name    : PositivityTheory.Rg.Sw.FFTSteps.CA.eval_pt_var
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:18:09.650901+00:00
-- url     : https://prove2.me/theorems/b052a2a2-5dcc-5f7a-96d3-ca9d46e826bd
-- title:
--   CA: eval pt var
-- statement:
--   The CA construction uses the eval pt var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GaussianPlaneIntegrals/CycAvgA.lean#L36-L40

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

theorem PositivityTheory.Rg.Sw.FFTSteps.CA.eval_pt_var (u : Matrix (Fin m) (Fin m) ℂ) (x : Fin m → Fin n → ℂ) (k : Fin m × Fin n × Bool) :
    eval (pt x) (subR u (X k)) = pt (act u x) k := by sorry
