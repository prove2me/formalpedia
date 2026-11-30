-- Prove2me | Theorems.hex_6c.hex_ad.Thm_GlobalTheory_MemN_GoodEx_exc_of_dvd
-- name    : GlobalTheory.MemN.GoodEx.exc_of_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:10:12.430502+00:00
-- url     : https://prove2.me/theorems/6cadfecd-02f9-5b86-bfcd-0ef43eb6b312
-- title:
--   Good Ex: exc of dvd
-- statement:
--   The Good Ex construction uses the exc of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L43-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L43-L82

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

theorem GlobalTheory.MemN.GoodEx.exc_of_dvd {g d a l s : ℕ} (hg : 2 ≤ g) (ha : 0 < a) (had : a < d) (hl : l.Prime)
    (h : g ^ d - 1 ∣ (g ^ a - 1) * l ^ s) : Exc g d l := by sorry
