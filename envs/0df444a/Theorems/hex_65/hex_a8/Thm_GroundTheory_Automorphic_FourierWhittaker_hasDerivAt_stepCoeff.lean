-- Prove2me | Theorems.hex_65.hex_a8.Thm_GroundTheory_Automorphic_FourierWhittaker_hasDerivAt_stepCoeff
-- name    : GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_stepCoeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:41:07.113502+00:00
-- url     : https://prove2.me/theorems/65a8db2a-8188-56e1-b435-9a7106619b1e
-- title:
--   Fourier Whittaker: has Deriv At step Coeff
-- statement:
--   The Fourier Whittaker construction uses the has Deriv At step Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L116-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Smooth.lean#L116-L161

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_stepCoeff (k : ℕ) {F F' : AdelicGLn.AdelicGL K n → ℂ} (hF : Continuous F)
    (hF' : Continuous F') {e : ℝ → AdelicGLn.AdelicGL K n} (he : Continuous e)
    (hadd : ∀ s r, e (s + r) = e s * e r) (he0 : e 0 = 1)
    (hd : ∀ g, HasDerivAt (fun s => F (g * e s)) (F' g) 0) (g : AdelicGLn.AdelicGL K n) :
    HasDerivAt (fun s => stepCoeff k F (g * e s)) (stepCoeff k F' g) 0 := by sorry
