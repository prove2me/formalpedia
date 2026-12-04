-- Prove2me | Theorems.hex_7f.hex_4c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_cuspQuot_surj_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.cuspQuot_surj_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:08:44.686181+00:00
-- url     : https://prove2.me/theorems/7f4cf26d-3b86-5e5b-9284-dfbb0cbd2d43
-- title:
--   Cuspidal Spectrum: cusp Quot surj eq
-- statement:
--   The Cuspidal Spectrum construction uses the cusp Quot surj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDecay.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDecay.lean#L36-L41

import Mathlib
import Definitions.hex_7a.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsSiegel
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.cuspQuot_surj_eq {φ ψ : AdelicGLn.AdelicGL K n → ℂ} (hφ : IsLeftInvariant φ)
    (hψ : IsLeftInvariant ψ) (h : ∀ y : Reduction.normOneGL K n, φ y = ψ y) :
    cuspQuot hφ = cuspQuot hψ := by sorry
