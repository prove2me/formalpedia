-- Prove2me | Theorems.hex_d8.hex_10.Thm_GlobalTheory_CompanionTheory_HopfLe_exists_factor_of_exact_field
-- name    : GlobalTheory.CompanionTheory.HopfLe.exists_factor_of_exact_field
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T13:19:20.223233+00:00
-- url     : https://prove2.me/theorems/d81033e8-d9a3-5fe5-ae8c-fa335e59afc0
-- title:
--   Hopf Le: exists factor of exact field
-- statement:
--   The Hopf Le construction uses the exists factor of exact field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFactorOfExactIsField.lean#L7-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsFactorOfExactIsField.lean#L7-L24

import Mathlib
import Definitions.hex_08.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialActionSecondFactor
import Definitions.hex_9d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFactorOfExactIsField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory.CatCoh MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx GlobalTheory.CompanionTheory.HopfLe
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe

theorem GlobalTheory.CompanionTheory.HopfLe.exists_factor_of_exact_field {K A B D : Type} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup D] [Module K D]
    (f : A →ₗ[K] B) (g : B →ₗ[K] D) (hfg : Function.Exact f g) (μ : B →ₗ[K] K)
    (hμ : ∀ a, μ (f a) = 0) : ∃ ρ : D →ₗ[K] K, μ = ρ ∘ₗ g := by sorry
