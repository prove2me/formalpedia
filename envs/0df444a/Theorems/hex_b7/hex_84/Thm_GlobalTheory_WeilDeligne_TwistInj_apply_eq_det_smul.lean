-- Prove2me | Theorems.hex_b7.hex_84.Thm_GlobalTheory_WeilDeligne_TwistInj_apply_eq_det_smul
-- name    : GlobalTheory.WeilDeligne.TwistInj.apply_eq_det_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:51:30.562892+00:00
-- url     : https://prove2.me/theorems/b784a2cf-c263-4c99-abee-859c4f0dd538
-- title:
--   Twist Inj: apply eq det smul
-- statement:
--   The Twist Inj construction uses the apply eq det smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterTensorOneDimInjective.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterTensorOneDimInjective.lean#L13-L22

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_aa.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParameterTensorOneDimInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne TensorProduct
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.TwistInj
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.WeilDeligne.TwistInj.apply_eq_det_smul (f : Module.End ℂ (Fin 1 → ℂ)) (v : Fin 1 → ℂ) :
    f v = LinearMap.det f • v := by sorry
