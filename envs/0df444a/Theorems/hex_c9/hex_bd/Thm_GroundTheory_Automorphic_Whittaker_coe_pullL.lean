-- Prove2me | Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_Whittaker_coe_pullL
-- name    : GroundTheory.Automorphic.Whittaker.coe_pullL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:16:34.273426+00:00
-- url     : https://prove2.me/theorems/c9bd8a8f-c2cd-5e51-95a2-89fbd84fccec
-- title:
--   Whittaker: coe pull L
-- statement:
--   The Whittaker construction uses the coe pull L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicDistribution.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicDistribution.lean#L21-L23

import Mathlib
import Definitions.hex_d5.hex_8b.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicGroups
import Definitions.hex_17.hex_16.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Topology Filter Set
open scoped RestrictedProduct
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
noncomputable section

theorem GroundTheory.Automorphic.Whittaker.coe_pullL {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (φ : locallyConstantCompactSupport Y ℂ ℂ) :
    ((pullL e φ : locallyConstantCompactSupport X ℂ ℂ) : X → ℂ) = (φ : Y → ℂ) ∘ e := by sorry

attribute [defeq] GroundTheory.Automorphic.Whittaker.coe_pullL
