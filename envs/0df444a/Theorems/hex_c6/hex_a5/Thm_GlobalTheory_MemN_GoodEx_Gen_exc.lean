-- Prove2me | Theorems.hex_c6.hex_a5.Thm_GlobalTheory_MemN_GoodEx_Gen_exc
-- name    : GlobalTheory.MemN.GoodEx.Gen.exc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:58:51.847518+00:00
-- url     : https://prove2.me/theorems/c6a5e62f-9b6a-5548-b0b5-5b1646996b2b
-- title:
--   Gen: exc
-- statement:
--   The Gen construction uses the exc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L272-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L272-L277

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

theorem GlobalTheory.MemN.GoodEx.Gen.exc {d : ℕ} {T : Finset (ZMod g)ˣ} {x y : Fbar g} (h : Gen d T x) {l s a : ℕ} (hl : l.Prime)
    (hy : y ∈ rootsBar (minpoly (ZMod g) x)) (ha : 0 < a) (had : a < d) (he : (y ^ l ^ s) ^ g ^ a = y ^ l ^ s) :
    Exc g d l := by sorry
