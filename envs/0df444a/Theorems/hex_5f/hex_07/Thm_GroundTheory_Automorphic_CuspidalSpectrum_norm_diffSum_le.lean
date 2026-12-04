-- Prove2me | Theorems.hex_5f.hex_07.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_diffSum_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_diffSum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:02:14.923074+00:00
-- url     : https://prove2.me/theorems/5f072901-7807-59b5-a9be-2cafcf2c3906
-- title:
--   Cuspidal Spectrum: norm diff Sum le
-- statement:
--   The Cuspidal Spectrum construction uses the norm diff Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L203-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L203-L274

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_diffSum_le {c : ℝ} (hc0 : 0 ≤ c)
    (hc : ∀ (Y : ArchMatrix K n) (j : Fin (archDim K n)), |(archBasis K n).repr Y j| ≤ c * ‖Y‖) :
    ∀ (k : ℕ) (ψ : archSmooth K n) (x : AdelicGLn.AdelicGL K n) (Y : Fin k → ArchMatrix K n),
      (∀ i j, Commute (Y i) (Y j)) → ∀ B : ℝ, 0 ≤ B →
      (∀ (J : Fin k → Fin (archDim K n)) (t : Fin k → ℝ), (∀ i, t i ∈ Icc (0 : ℝ) 1) →
        ‖(uAction (uJ k J) ψ : AdelicGLn.AdelicGL K n → ℂ) (x * archExp (∑ i, t i • Y i))‖ ≤ B) →
      ‖diffSum (ψ : AdelicGLn.AdelicGL K n → ℂ) x Y‖ ≤ (archDim K n * c) ^ k * (∏ i, ‖Y i‖) * B
  := by sorry
