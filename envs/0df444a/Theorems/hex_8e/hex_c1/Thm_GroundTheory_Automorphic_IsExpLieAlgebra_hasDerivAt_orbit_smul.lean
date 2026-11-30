-- Prove2me | Theorems.hex_8e.hex_c1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_hasDerivAt_orbit_smul
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.hasDerivAt_orbit_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:51.798953+00:00
-- url     : https://prove2.me/theorems/8ec19c3e-9bf1-54dc-ac52-57f8cd4985e7
-- title:
--   Is Exp Lie Algebra: has Deriv At orbit smul
-- statement:
--   The Is Exp Lie Algebra construction uses the has Deriv At orbit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/Density.lean#L18-L28

import Mathlib
import Definitions.hex_4d.hex_f2.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_MultOne
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory NormedSpace Set Filter Topology Metric
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.hasDerivAt_orbit_smul {v : E} (hv : h.IsSmoothVector π v) (X : 𝔤) (t : ℝ) :
    HasDerivAt (fun s : ℝ => π (h.expG (s • X)) v) (π (h.expG (t • X)) (h.derivOp π X v)) t := by sorry
