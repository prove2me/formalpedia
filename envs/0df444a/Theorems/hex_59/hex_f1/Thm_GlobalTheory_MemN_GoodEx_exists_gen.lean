-- Prove2me | Theorems.hex_59.hex_f1.Thm_GlobalTheory_MemN_GoodEx_exists_gen
-- name    : GlobalTheory.MemN.GoodEx.exists_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:56.814258+00:00
-- url     : https://prove2.me/theorems/59f1b17e-2544-5412-85c6-4633492c44b1
-- title:
--   Good Ex: exists gen
-- statement:
--   The Good Ex construction uses the exists gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L189-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L189-L256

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
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.MemN.GoodEx.exists_gen (hg4 : g % 4 = 1) {d : ℕ} (hd : 2 ≤ d) (T : Finset (ZMod g)ˣ) (hT : T.card + 1 < g) :
    ∃ x : Fbar g, Gen d T x := by sorry
