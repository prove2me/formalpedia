-- Prove2me | Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.coeFn_cuspToL2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:08:58.435485+00:00
-- url     : https://prove2.me/theorems/addc1b08-c85b-50e6-a660-e5a6b9871cee
-- title:
--   Cuspidal Spectrum: coe Fn cusp To L2
-- statement:
--   The Cuspidal Spectrum construction uses the coe Fn cusp To L2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDecay.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDecay.lean#L78-L81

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
variable (μ : Measure (Reduction.normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.coeFn_cuspToL2 (φ : cuspForms K n) :
    ((cuspToL2 μ φ : cuspidalL2 μ) : Lp ℂ 2 (quotientMeasure Γ₁ μ)) =ᵐ[quotientMeasure Γ₁ μ]
      cuspQuot φ.2.1.isLeftInvariant := by sorry
