-- Prove2me | Theorems.hex_4f.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_exists_pow_mul_sum_c1f51afb7b98
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_exists_pow_mul_sum_c1f51afb7b98
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:33.830726+00:00
-- url     : https://prove2.me/theorems/4f31b040-c752-5bdc-81ea-de1e22c7ba70
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality exists pow mul sum c1f51afb7b98: P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality exists pow mul sum c1f51afb7b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality exists pow mul sum c1f51afb7b98 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality exists pow mul sum c1f51afb7b98 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassPartialZetaIntegrality.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassPartialZetaIntegrality.lean#L35-L42

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_2d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationAlt
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Definitions.hex_40.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZetaSpecialValueDenominatorBoundStatement
import Definitions.hex_30.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassPartialZetaIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Integrality

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_exists_pow_mul_sum_c1f51afb7b98 {J : Type} (S : Finset J) (l : ℕ) (q : J → ℚ) (K : J → ℕ) (z : J → ℤ)
    (h : ∀ j, (l : ℚ) ^ K j * q j = z j) : ∃ (K' : ℕ) (Z : ℤ), (l : ℚ) ^ K' * ∑ j ∈ S, q j = Z := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Integrality».«exists_pow_mul_sum» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_exists_pow_mul_sum_c1f51afb7b98
