-- Prove2me | Theorems.hex_73.hex_d2.Thm_GlobalTheory_CompanionTheory_GGPS_continuous_of_rightInvariant
-- name    : GlobalTheory.CompanionTheory.GGPS.continuous_of_rightInvariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:30:49.746358+00:00
-- url     : https://prove2.me/theorems/73d20d4f-b49c-5f60-8eeb-c40a83f43b69
-- title:
--   GGPS: continuous of right Invariant
-- statement:
--   The GGPS construction uses the continuous of right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean#L19-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean#L19-L57

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GGPS
open MeasureTheory Set Filter Topology Function IsDedekindDomain
open AutomorphicForm CuspidalSpectrum
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.GGPS.continuous_of_rightInvariant {φ : AdelicGLn.AdelicGL K n → ℂ} (hs : IsArchSmooth φ)
    {U : Subgroup (AdelicGLn.integralFiniteGL K n)}
    (hU : IsOpen (U : Set (AdelicGLn.integralFiniteGL K n)))
    (hinv : ∀ (g : AdelicGLn.AdelicGL K n) (u : U),
      φ (g * finEmb K n ((u : AdelicGLn.integralFiniteGL K n) : AdelicGLn.FiniteAdelicGL K n)) = φ g) :
    Continuous φ := by sorry
