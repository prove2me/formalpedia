-- Prove2me | Theorems.hex_50.hex_0a.Thm_GlobalTheory_MemN_GoodEx_pow_of_dvd
-- name    : GlobalTheory.MemN.GoodEx.pow_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:55.178924+00:00
-- url     : https://prove2.me/theorems/500ad670-b89d-593c-99c6-9ff1401bfcf0
-- title:
--   Good Ex: pow of dvd
-- statement:
--   The Good Ex construction uses the pow of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L84-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L84-L128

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

theorem GlobalTheory.MemN.GoodEx.pow_of_dvd {g d l s : ℕ} (hg : 2 ≤ g) (hg4 : g % 4 = 1) (hd : 2 ≤ d) (hl : l.Prime)
    (h : g ^ d - 1 ∣ (g - 1) * l ^ s) : (∃ t, g ^ d - 1 = (g - 1) * l ^ (t + 1)) ∧ ¬ l ∣ g - 1 := by sorry
