-- Prove2me | Theorems.hex_da.hex_9c.Thm_P2M_GroundTheory_Heights__Theta_Ex1GL_exists_approx_e7c15e6a86cd
-- name    : P2M_GroundTheory_Heights__Theta_Ex1GL_exists_approx_e7c15e6a86cd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T15:25:50.73787+00:00
-- url     : https://prove2.me/theorems/da9cd497-4393-57e3-99fa-153b848157c6
-- title:
--   P2 M Ground Theory Heights  Theta Ex1 GL exists approx e7c15e6a86cd: P2 M Ground Theory Heights  Theta Ex1 GL exists approx e7c15e6a86cd
-- statement:
--   The P2 M Ground Theory Heights  Theta Ex1 GL exists approx e7c15e6a86cd construction uses the P2 M Ground Theory Heights  Theta Ex1 GL exists approx e7c15e6a86cd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/AlgebraMapFMemLocIntegers.lean#L74-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/WeilPolarization/AlgebraMapFMemLocIntegers.lean#L74-L142

import Mathlib
import Definitions.hex_81.hex_4e.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_IsSelfDualAtLatticeAtStd
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_a0.hex_c8.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_WeilPolarization_AlgebraMapFMemLocIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open Module Matrix NumberField IsDedekindDomain TensorProduct GroundTheory.Automorphic
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Theta.Ex1GL
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable (v : HeightOneSpectrum (𝓞 F))

theorem P2M_GroundTheory_Heights__Theta_Ex1GL_exists_approx_e7c15e6a86cd (S : Finset (HeightOneSpectrum (𝓞 F))) (N : 𝓞 F) (hN : N ≠ 0)
    {r : v.adicCompletion F} (hr : r ∈ v.adicCompletionIntegers F) :
    ∃ b : 𝓞 F, (∃ o ∈ v.adicCompletionIntegers F,
        algebraMap F (v.adicCompletion F) (b : F) - r = algebraMap F (v.adicCompletion F) (N : F) * o) ∧
      ∀ u ∈ S, u ≠ v → ∃ o ∈ u.adicCompletionIntegers F,
        algebraMap F (u.adicCompletion F) (b : F) = algebraMap F (u.adicCompletion F) (N : F) * o := by sorry

alias «GroundTheory».«Heights₂».«Theta».«Ex1GL».«exists_approx» := P2M_GroundTheory_Heights__Theta_Ex1GL_exists_approx_e7c15e6a86cd
