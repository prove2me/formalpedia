-- Prove2me | Theorems.hex_c1.hex_a0.Thm_GlobalTheory_UnramDiscr_embedding_eq
-- name    : GlobalTheory.UnramDiscr.embedding_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:11:14.679885+00:00
-- url     : https://prove2.me/theorems/c1a01d1c-7b6b-5f18-8b28-32309b1da800
-- title:
--   Unram Discr: embedding eq
-- statement:
--   The Unram Discr construction uses the embedding eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L18-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IneLeFixingSubgroup.lean#L18-L58

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr
open NumberField IsDedekindDomain

theorem GlobalTheory.UnramDiscr.embedding_eq {K Ω : Type*} [Field K] [NumberField K]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (A : ValuationSubring Ω)
    (hd : ¬ A.valuation ((discr K : ℤ) : Ω) < 1)
    (f g : K →+* Ω) (h : ∀ x : 𝓞 K, A.valuation (f x - g x) < 1) : f = g := by sorry
