-- Prove2me | Theorems.hex_59.hex_2b.Thm_PositivityTheory_Rg_Rs_ctstepglue_bnd_ctn
-- name    : PositivityTheory.Rg.Rs.ctstepglue.bnd_ctn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:54.93801+00:00
-- url     : https://prove2.me/theorems/592b5b44-4c08-5c96-9c16-55a84b95498c
-- title:
--   ctstepglue: bnd ctn
-- statement:
--   The ctstepglue construction uses the bnd ctn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConstantTermSteps/UnipGLMemAdelicBorel.lean#L58-L73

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

theorem PositivityTheory.Rg.Rs.ctstepglue.bnd_ctn {r : ℕ} {φ : AdelicGLn.AdelicGL K n → ℂ} {m : ℕ → ℝ} (h : Bnd φ m) :
    Bnd (ctn r φ) m := by sorry
