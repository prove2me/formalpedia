-- Prove2me | Theorems.hex_af.hex_a8.Thm_GlobalTheory_CompanionTheory_SemistableSpecial_isRadical_span_sup
-- name    : GlobalTheory.CompanionTheory.SemistableSpecial.isRadical_span_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:57:15.943781+00:00
-- url     : https://prove2.me/theorems/afa80f79-1195-5eeb-bb51-8b5acd3ec186
-- title:
--   Semistable Special: is Radical span sup
-- statement:
--   The Semistable Special construction uses the is Radical span sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableSpecialFibreProperty.lean#L34-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableSpecialFibreProperty.lean#L34-L88

import Mathlib
import Definitions.hex_4c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibreProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SemistableSpecial
open MvPolynomial

theorem GlobalTheory.CompanionTheory.SemistableSpecial.isRadical_span_sup {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {σ : Type} (s : Finset σ) :
    (Ideal.span {(∏ i ∈ s, (X i : MvPolynomial σ O)) - C ϖ} ⊔
      Ideal.span {(C ϖ : MvPolynomial σ O)}).IsRadical := by sorry
