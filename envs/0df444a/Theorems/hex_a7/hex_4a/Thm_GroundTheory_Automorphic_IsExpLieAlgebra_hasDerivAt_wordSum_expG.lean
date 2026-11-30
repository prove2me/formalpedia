-- Prove2me | Theorems.hex_a7.hex_4a.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasDerivAt_wordSum_expG
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.hasDerivAt_wordSum_expG
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:47:52.225125+00:00
-- url     : https://prove2.me/theorems/a74ac443-6067-4d89-bebe-e3f9e6fbfacf
-- title:
--   Is Exp Lie Algebra: has Deriv At word Sum exp G
-- statement:
--   The Is Exp Lie Algebra construction uses the has Deriv At word Sum exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/CenterCommute.lean#L105-L117

import Mathlib
import Definitions.hex_2b.hex_4b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_GL2BumpFunctions_ParametrixLie
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (π : BanachRep G E)
variable [CompleteSpace E]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.hasDerivAt_wordSum_expG (hπ : ∀ g, ‖π g‖ ≤ 1) {w : E} (hw : h.IsSmoothVector π w) (X : 𝔤) :
    ∀ L : List (ℂ × List 𝔤), HasDerivAt (fun s : ℝ => h.wordSum π L (π (h.expG (s • X)) w))
      (h.wordSum π L (h.derivOp π X w)) 0
  := by sorry
