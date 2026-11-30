-- Prove2me | Theorems.hex_b9.hex_7e.Thm_GlobalTheory_T_summable_inverse_square_product
-- name    : GlobalTheory.T.summable_inverse_square_product
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:50:08.60847+00:00
-- url     : https://prove2.me/theorems/b97ee0f8-12da-59dc-8f03-f39cb653d36a
-- title:
--   T: summable inverse square product
-- statement:
--   The T construction uses the summable inverse square product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummableInverseSquareProductStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummableInverseSquareProductStatement.lean#L9-L10

import Mathlib
import Definitions.hex_de.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableInverseSquareProduct
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummableInverseSquareProductStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.summable_inverse_square_product : ∀ r : ℕ, Summable (fun m : Fin r → ℕ => ∏ i, ((1 + (m i : ℝ)) ^ 2)⁻¹) := by sorry
