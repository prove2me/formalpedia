-- Prove2me | Theorems.hex_c7.hex_28.Thm_GroundTheory_Automorphic_GJStandardLCuspidal_matrixCoeff_eq_inner
-- name    : GroundTheory.Automorphic.GJStandardLCuspidal.matrixCoeff_eq_inner
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T00:30:18.97109+00:00
-- url     : https://prove2.me/theorems/c72885bb-5fdd-5004-a726-4ae2ac7495b3
-- title:
--   GJStandard LCuspidal: matrix Coeff eq inner
-- statement:
--   The GJStandard LCuspidal construction uses the matrix Coeff eq inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L184-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJStandardLCuspidalGen.lean#L184-L207

import Mathlib
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Definitions.hex_52.hex_48.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CuspidalRepBasic
import Definitions.hex_f2.hex_d5.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeSatakeRep
import Definitions.hex_d1.hex_0b.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLCuspidalGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.HeckeAlgebra
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJStandardLCuspidal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open AutomorphicForm CuspidalSpectrum RightCosetSpace
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJStandardLCuspidal.matrixCoeff_eq_inner {φ : cuspForms K n} (hφ : φ ∈ centralCuspForms K n)
    (g : AdelicGLn.AdelicGL K n) :
    GJGlobal.matrixCoeff μ (φ : AdelicGLn.AdelicGL K n → ℂ) φ g =
      inner ℂ (cuspToL2 μ φ) (cuspRep μ (toOne g) (cuspToL2 μ φ)) := by sorry
