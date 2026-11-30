-- Prove2me | Theorems.hex_d7.hex_b1.Thm_GroundTheory_Automorphic_FourierWhittaker_vecCoeff_zero_of_isCuspidal
-- name    : GroundTheory.Automorphic.FourierWhittaker.vecCoeff_zero_of_isCuspidal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T23:10:04.726541+00:00
-- url     : https://prove2.me/theorems/d7b10dd3-0e7b-43a3-a56c-075263e0cc91
-- title:
--   Fourier Whittaker: vec Coeff zero of is Cuspidal
-- statement:
--   The Fourier Whittaker construction uses the vec Coeff zero of is Cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L239-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FourierWhittaker/IsAddFundamentalDomainShearSymm.lean#L239-L245

import Mathlib
import Definitions.hex_a8.hex_ff.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Single
import Definitions.hex_de.hex_b6.Def_GroundTheory_AutomorphicForms_FourierWhittaker_IsAddFundamentalDomainShearSymm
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
variable {n : ℕ}

theorem GroundTheory.Automorphic.FourierWhittaker.vecCoeff_zero_of_isCuspidal {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hc : Continuous ϕ)
    (hl : IsLeftInvariant ϕ) (hcusp : IsCuspidal ϕ) {k : ℕ} (hk0 : 0 < k) (hk : k < n)
    (g : AdelicGLn.AdelicGL K n) :
    vecCoeff (fun x => partialCoeff ϕ (k + 1) (colGL k x * g)) 0 = 0 := by sorry
