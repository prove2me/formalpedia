-- Prove2me | Theorems.hex_8c.hex_55.Thm_GroundTheory_Automorphic_GJGlobal_UnfoldGL_tsum_rank_eq
-- name    : GroundTheory.Automorphic.GJGlobal.UnfoldGL.tsum_rank_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:20.883491+00:00
-- url     : https://prove2.me/theorems/8c555276-6737-5b05-b5f2-f649aabfc9c4
-- title:
--   Unfold GL: tsum rank eq
-- statement:
--   The Unfold GL construction uses the tsum rank eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L85-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfold.lean#L85-L116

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

theorem GroundTheory.Automorphic.GJGlobal.UnfoldGL.tsum_rank_eq {k : ℕ} (hk : k ≤ n) (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ)
    (y : AdelicGLn.AdelicGL K n) (g : normOneGL K n)
    (hs : Summable fun ξ : Matrix (Fin n) (Fin n) K => ‖Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) *
      ratMat ξ * ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]))‖) :
    ∑' ξ : {ξ : Matrix (Fin n) (Fin n) K // ξ.rank = n - k},
        Φ ((y : Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat (ξ : Matrix (Fin n) (Fin n) K) *
          ((g : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K])) =
      ∑' γ : GL (Fin n) K, (fundamentalDomain (parabolicOne K n k)).indicator (thetaR k Φ y)
        (ratOne K n γ * g) := by sorry
