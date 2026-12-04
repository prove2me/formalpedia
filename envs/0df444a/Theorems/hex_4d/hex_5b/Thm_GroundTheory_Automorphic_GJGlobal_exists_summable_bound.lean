-- Prove2me | Theorems.hex_4d.hex_5b.Thm_GroundTheory_Automorphic_GJGlobal_exists_summable_bound
-- name    : GroundTheory.Automorphic.GJGlobal.exists_summable_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:26:39.486485+00:00
-- url     : https://prove2.me/theorems/4d5bbae0-d16d-5a6c-9734-8bb0284c4dfc
-- title:
--   GJGlobal: exists summable bound
-- statement:
--   The GJGlobal construction uses the exists summable bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L39-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLatticeCont.lean#L39-L93

import Mathlib
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Definitions.hex_4f.hex_a5.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeCont
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.exists_summable_bound {Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ}
    (hΦ : Φ ∈ matrixSchwartzBruhat K n) (t₁ : {r : ℝ // 0 < r})
    {A B : Set (AdelicGLn.AdelicGL K n)} (hA : IsCompact A) (hB : IsCompact B) :
    ∃ u : Matrix (Fin n) (Fin n) K → ℝ, Summable u ∧ ∀ t : {r : ℝ // 0 < r}, (t₁ : ℝ) ≤ t →
      ∀ a ∈ A, ∀ b ∈ B, ∀ ξ, ‖Φ (((Reduction.centralSection K n t * a : AdelicGLn.AdelicGL K n) :
        Matrix (Fin n) (Fin n) 𝔸[K]) * ratMat ξ * (b : Matrix (Fin n) (Fin n) 𝔸[K]))‖ ≤ u ξ := by sorry
