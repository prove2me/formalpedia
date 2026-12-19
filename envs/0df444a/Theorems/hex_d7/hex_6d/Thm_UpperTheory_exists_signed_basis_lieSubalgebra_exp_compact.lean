-- Prove2me | Theorems.hex_d7.hex_6d.Thm_UpperTheory_exists_signed_basis_lieSubalgebra_exp_compact
-- name    : UpperTheory.exists_signed_basis_lieSubalgebra_exp_compact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:45:42.112269+00:00
-- url     : https://prove2.me/theorems/d76dd30d-879c-5720-9881-251497020813
-- title:
--   Upper Theory: exists signed basis lie Subalgebra exp compact
-- statement:
--   The Upper Theory construction uses the exists signed basis lie Subalgebra exp compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsSignedBasisLieSubalgebraExpCompact.lean#L11-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/ExistsSignedBasisLieSubalgebraExpCompact.lean#L11-L40

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_ea.hex_4a.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedOrthonormalBasisOfIsCompl
import Definitions.hex_e1.hex_3b.Def_Development_AutomorphicArithmetic_TwistedTraces_TrFormDefiniteOnArchSkewArchHerm
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_TwistedTraces_ExistsSignedBasisLieSubalgebraExpCompact
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C Polynomial Topology
attribute [local instance 100] LieRing.ofAssociativeRing

theorem UpperTheory.exists_signed_basis_lieSubalgebra_exp_compact :
    ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), ∃ B : LinearMap.BilinForm ℝ (isExpLieAlgebra K n).lieSubalgebra, (∀ X Y, B X Y = trForm K n X Y) ∧ (∀ X Y, B X Y = B Y X) ∧ ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra) (ε : Fin d → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i j, B (b i) (b j) = if i = j then ε i else 0) ∧ ∀ i, ε i = -1 → ∀ t : ℝ, (isExpLieAlgebra K n).expG (t • (isExpLieAlgebra K n).ofLie (b i)) ∈ archCompact K n := by sorry
