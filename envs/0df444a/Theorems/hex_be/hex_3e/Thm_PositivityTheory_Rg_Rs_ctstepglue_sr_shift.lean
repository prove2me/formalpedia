-- Prove2me | Theorems.hex_be.hex_3e.Thm_PositivityTheory_Rg_Rs_ctstepglue_sr_shift
-- name    : PositivityTheory.Rg.Rs.ctstepglue.sr_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:33:56.11997+00:00
-- url     : https://prove2.me/theorems/be3ec48f-78d4-578e-9ce6-3bc84762eb12
-- title:
--   ctstepglue: sr shift
-- statement:
--   The ctstepglue construction uses the sr shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L116-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L116-L125

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_45.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_ConjBlock
import Definitions.hex_e5.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConstantTermSteps_UnipGLMemAdelicBorel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology Polynomial
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.ctstepglue
open PositivityTheory.Rg.Rs.An
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.ctstepglue.sr_shift {r : ℕ} (hr : 0 < r) (hrn : r < n) (x : Fin n → ℝ) (s : ℝ) (r' : ℕ) :
    sr (shift r x s) r' = sr x r' + if r' = r then s else 0 := by sorry
