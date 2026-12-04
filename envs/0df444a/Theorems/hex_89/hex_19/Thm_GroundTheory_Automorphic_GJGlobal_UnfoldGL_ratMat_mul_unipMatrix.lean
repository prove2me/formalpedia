-- Prove2me | Theorems.hex_89.hex_19.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_ratMat_mul_unipMatrix
-- name    : GroundTheory.Automorphic.GJGlobal.UnfoldGL.ratMat_mul_unipMatrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:40:52.227477+00:00
-- url     : https://prove2.me/theorems/8919de47-d51e-509d-bd60-6fb1eb5fbdd4
-- title:
--   Unfold GL: rat Mat mul unip Matrix
-- statement:
--   The Unfold GL construction uses the rat Mat mul unip Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L146-L156

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.UnfoldGL.ratMat_mul_unipMatrix {k : ℕ} {Z : Matrix (Fin n) (Fin n) K}
    (hZ : ∀ i j : Fin n, (j : ℕ) < k → Z i j = 0) (X : UPos n k → 𝔸[K]) :
    ratMat Z * unipMatrix X = ratMat Z := by sorry
