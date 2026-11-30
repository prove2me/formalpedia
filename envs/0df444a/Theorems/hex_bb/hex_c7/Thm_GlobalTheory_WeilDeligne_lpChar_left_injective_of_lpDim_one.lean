-- Prove2me | Theorems.hex_bb.hex_c7.Thm_GlobalTheory_WeilDeligne_lpChar_left_injective_of_lpDim_one
-- name    : GlobalTheory.WeilDeligne.lpChar_left_injective_of_lpDim_one
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:28.286945+00:00
-- url     : https://prove2.me/theorems/bbc792d9-4854-5d9d-8dda-e6ac4ce70ff3
-- title:
--   Weil Deligne: lp Char left injective of lp Dim one
-- statement:
--   The Weil Deligne construction uses the lp Char left injective of lp Dim one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterTensorOneDimInjective.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/WeilDeligneParameterTensorOneDimInjective.lean#L80-L92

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
open GlobalTheory.WeilDeligne.TwistInj

theorem GlobalTheory.WeilDeligne.lpChar_left_injective_of_lpDim_one : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w) (a b c : WD h), c.lpDim = 1 → a.lpChar c = b.lpChar c → a = b := by sorry
