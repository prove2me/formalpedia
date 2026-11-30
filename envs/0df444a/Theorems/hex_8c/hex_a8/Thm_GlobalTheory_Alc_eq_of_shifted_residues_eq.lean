-- Prove2me | Theorems.hex_8c.hex_a8.Thm_GlobalTheory_Alc_eq_of_shifted_residues_eq
-- name    : GlobalTheory.Alc.eq_of_shifted_residues_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:39.113769+00:00
-- url     : https://prove2.me/theorems/8ca8d82c-9b60-5703-8862-ebd4c1f3ed05
-- title:
--   Alc: eq of shifted residues eq
-- statement:
--   The Alc construction uses the eq of shifted residues eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOfDominantWeightsLowestAlcoveLinked.lean#L21-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqOfDominantWeightsLowestAlcoveLinked.lean#L21-L119

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_51.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOfDominantWeightsLowestAlcoveLinked
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.eq_of_shifted_residues_eq :
    ∀ (p N : ℕ), p.Prime → ∀ (ν μ : Fin N → ℕ), Antitone ν → Antitone μ →
      (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ μ ⟨0, h⟩ ≤ ν ⟨0, h⟩ ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) →
      (∀ x : ZMod p, (Finset.univ.filter fun i : Fin N => ((ν i + (N - 1 - i.val) : ℕ) : ZMod p) = x).card
        = (Finset.univ.filter fun i : Fin N => ((μ i + (N - 1 - i.val) : ℕ) : ZMod p) = x).card) →
      μ = ν := by sorry
