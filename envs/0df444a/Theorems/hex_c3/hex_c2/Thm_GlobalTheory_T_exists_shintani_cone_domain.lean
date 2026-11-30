-- Prove2me | Theorems.hex_c3.hex_c2.Thm_GlobalTheory_T_exists_shintani_cone_domain
-- name    : GlobalTheory.T.exists_shintani_cone_domain
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:32:40.120108+00:00
-- url     : https://prove2.me/theorems/c3c2c17c-169b-5aee-85e7-0f64c131572a
-- title:
--   T: exists shintani cone domain
-- statement:
--   The T construction uses the exists shintani cone domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsShintaniConeDomainStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsShintaniConeDomainStatement.lean#L8-L10

import Mathlib
import Definitions.hex_b5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomain
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_a6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_shintani_cone_domain : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
  ∃ (ι : Type) (_ : Fintype ι) (r : ι → ℕ) (v : ∀ c, Fin (r c) → F), IsConeDomain 𝔣 r v := by sorry
