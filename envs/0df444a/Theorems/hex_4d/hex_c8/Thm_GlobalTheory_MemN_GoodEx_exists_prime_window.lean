-- Prove2me | Theorems.hex_4d.hex_c8.Thm_GlobalTheory_MemN_GoodEx_exists_prime_window
-- name    : GlobalTheory.MemN.GoodEx.exists_prime_window
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:53.317574+00:00
-- url     : https://prove2.me/theorems/4dc8ad80-7f14-5c92-b8f0-9978c2d15a40
-- title:
--   Good Ex: exists prime window
-- statement:
--   The Good Ex construction uses the exists prime window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L11-L41

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx

theorem GlobalTheory.MemN.GoodEx.exists_prime_window (N : ℕ) (hN : 8 ≤ N) : ∃ p : ℕ, p.Prime ∧ N < 2 * p ∧ p + 3 ≤ N := by sorry
