-- Prove2me | Theorems.hex_50.hex_c7.Thm_GlobalTheory_T_size_power_le_inverse_square_product
-- name    : GlobalTheory.T.size_power_le_inverse_square_product
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:49:42.855144+00:00
-- url     : https://prove2.me/theorems/50c7e862-69ee-53cd-9e48-d3535d1873cb
-- title:
--   T: size power le inverse square product
-- statement:
--   The T construction uses the size power le inverse square product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SizePowerLeInverseSquareProductStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SizePowerLeInverseSquareProductStatement.lean#L9-L11

import Mathlib
import Definitions.hex_cb.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SizePowerLeInverseSquareProduct
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_f6.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SizePowerLeInverseSquareProductStatement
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

theorem GlobalTheory.T.size_power_le_inverse_square_product : ∀ (r n B N : ℕ) (cs : List (Fin r)) (m : Fin r → ℕ), n * B + 2 ≤ N → (∀ i, cs.count i = N ∨ m i = 0) →
  sizeE (fun i => (m i : ℝ)) ^ ((n : ℤ) * (B : ℤ) - (cs.length : ℤ)) ≤ ∏ i, ((1 + (m i : ℝ)) ^ 2)⁻¹ := by sorry
