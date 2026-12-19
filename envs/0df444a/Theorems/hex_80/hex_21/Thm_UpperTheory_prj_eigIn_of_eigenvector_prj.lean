-- Prove2me | Theorems.hex_80.hex_21.Thm_UpperTheory_prj_eigIn_of_eigenvector_prj
-- name    : UpperTheory.prj_eigIn_of_eigenvector_prj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T00:35:19.611719+00:00
-- url     : https://prove2.me/theorems/8021178c-31a6-57a2-a503-fd457b5681e1
-- title:
--   Upper Theory: prj eig In of eigenvector prj
-- statement:
--   The Upper Theory construction uses the prj eig In of eigenvector prj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/PrjEigInOfEigenvectorPrj.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/PrjEigInOfEigenvectorPrj.lean#L6-L41

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_7c.hex_5a.Def_Development_AutomorphicArithmetic_TwistedTraces_PrjEigInOfEigenvectorPrj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C

theorem UpperTheory.prj_eigIn_of_eigenvector_prj :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (W : Submodule ℂ H) (A : H →L[ℂ] H), IsClosed (W : Set H) → IsSelfAdjoint A → ∀ (v : H) (μ x : ℝ), A (prj W v) = (μ : ℂ) • prj W v → prj (eigIn W A x) v = if x = μ then prj W v else 0 := by sorry
