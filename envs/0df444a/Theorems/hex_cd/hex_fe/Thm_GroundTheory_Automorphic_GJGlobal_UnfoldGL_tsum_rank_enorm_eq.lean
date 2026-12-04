-- Prove2me | Theorems.hex_cd.hex_fe.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_tsum_rank_enorm_eq
-- name    : GroundTheory.Automorphic.GJGlobal.UnfoldGL.tsum_rank_enorm_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:41:57.120485+00:00
-- url     : https://prove2.me/theorems/cdfe5ab9-be4c-52a5-ad58-ff3b6d24ebac
-- title:
--   Unfold GL: tsum rank enorm eq
-- statement:
--   The Unfold GL construction uses the tsum rank enorm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L118-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L118-L144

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

theorem GroundTheory.Automorphic.GJGlobal.UnfoldGL.tsum_rank_enorm_eq {k : ℕ} (hk : k ≤ n) (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ)
    (y : AdelicGLn.AdelicGL K n) (g : normOneGL K n) :
    ∑' ξ : {ξ : Matrix (Fin n) (Fin n) K // ξ.rank = n - k},
        ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat (ξ : Matrix (Fin n) (Fin n) K) *
          ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))‖ₑ =
      ∑' γ : GL (Fin n) K, (fundamentalDomain (parabolicOne K n k)).indicator
        (fun h : normOneGL K n => ∑' Z : R (K := K) (n := n) k,
          ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat (Z : Matrix (Fin n) (Fin n) K) *
            ((h : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))‖ₑ)
        (ratOne K n γ * g) := by sorry
