-- Prove2me | Theorems.hex_5a.hex_be.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_coe_rankEquiv
-- name    : GroundTheory.Automorphic.GJGlobal.UnfoldGL.coe_rankEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:18:23.014877+00:00
-- url     : https://prove2.me/theorems/5abeeaf0-2f6e-52d4-b706-e7d54114edbe
-- title:
--   Unfold GL: coe rank Equiv
-- statement:
--   The Unfold GL construction uses the coe rank Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L71-L74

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

theorem GroundTheory.Automorphic.GJGlobal.UnfoldGL.coe_rankEquiv {k : ℕ} (hk : k ≤ n) (g : normOneGL K n) (x : reps k g × R (K := K) (n := n) k) :
    ((rankEquiv hk g x : {ξ : Matrix (Fin n) (Fin n) K // ξ.rank = n - k}) : Matrix (Fin n) (Fin n) K) =
      (x.2 : Matrix (Fin n) (Fin n) K) * ((x.1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by sorry
