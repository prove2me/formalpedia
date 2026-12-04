-- Prove2me | Theorems.hex_8b.hex_0f.Thm_GlobalTheory_CompanionTheory_GGPS_altSum_truncInf_eq_diffSum
-- name    : GlobalTheory.CompanionTheory.GGPS.altSum_truncInf_eq_diffSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:30:37.620802+00:00
-- url     : https://prove2.me/theorems/8b0f31db-737e-5a0c-954b-3d8c7f6f7571
-- title:
--   GGPS: alt Sum trunc Inf eq diff Sum
-- statement:
--   The GGPS construction uses the alt Sum trunc Inf eq diff Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothAutomorphicOpenInvariant.lean#L120-L134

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

theorem GlobalTheory.CompanionTheory.GGPS.altSum_truncInf_eq_diffSum {r : ℕ} (φ : AdelicGLn.AdelicGL K n → ℂ)
    (x : AdelicGLn.AdelicGL K n) {k : ℕ} (y : Fin k → UPos n r → 𝔸[K]) :
    altSum k (fun s => φ (unipGL (truncInf s) * x)) y 0 =
      diffSum φ x (fun i => conjArch K n x (truncInf (y i))) := by sorry
