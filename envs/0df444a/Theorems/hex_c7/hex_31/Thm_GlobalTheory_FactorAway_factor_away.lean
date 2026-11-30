-- Prove2me | Theorems.hex_c7.hex_31.Thm_GlobalTheory_FactorAway_factor_away
-- name    : GlobalTheory.FactorAway.factor_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:18.727948+00:00
-- url     : https://prove2.me/theorems/c731e6c9-d870-5b15-a6dc-596b9d766ee5
-- title:
--   Factor Away: factor away
-- statement:
--   The Factor Away construction uses the factor away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLocalizationAtPrimeFactorsThroughAway.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgHomLocalizationAtPrimeFactorsThroughAway.lean#L8-L29

import Mathlib
import Definitions.hex_d2.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumDen
import Definitions.hex_72.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLocalizationAtPrimeFactorsThroughAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory
open GlobalTheory.FactorAway

theorem GlobalTheory.FactorAway.factor_away : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra.FinitePresentation R A] (p : Ideal B) [p.IsPrime]
    (φ : A →ₐ[R] Localization.AtPrime p), ∃ (g : B) (hg : g ∉ p)
      (ψ : A →ₐ[R] Localization.Away g), ∀ a, Localization.awayLift
        (algebraMap B (Localization.AtPrime p)) g
        (IsLocalization.map_units (Localization.AtPrime p) (⟨g, hg⟩ : p.primeCompl)) (ψ a) = φ a := by sorry
