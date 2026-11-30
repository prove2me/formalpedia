-- Prove2me | Theorems.hex_60.hex_24.Thm_GroundTheory_Automorphic_FourierWhittaker_setIntegral_vecDomain_sum
-- name    : GroundTheory.Automorphic.FourierWhittaker.setIntegral_vecDomain_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:07:51.3557+00:00
-- url     : https://prove2.me/theorems/6024a8c1-27d0-4322-9925-2bfd48e4a3a6
-- title:
--   Fourier Whittaker: set Integral vec Domain sum
-- statement:
--   The Fourier Whittaker construction uses the set Integral vec Domain sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L17-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/Single.lean#L17-L66

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Automorphic.FourierWhittaker.setIntegral_vecDomain_sum {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂]
    (e : ι ≃ ι₁ ⊕ ι₂) {h : (ι → 𝔸[K]) → ℂ} (hc : Continuous h) :
    ∫ z in vecDomain K ι, h z ∂vecMeasure K ι =
      ∫ x in vecDomain K ι₁, ∫ y in vecDomain K ι₂, h (fun i => Sum.elim x y (e i))
        ∂vecMeasure K ι₂ ∂vecMeasure K ι₁ := by sorry
