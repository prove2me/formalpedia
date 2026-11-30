-- Prove2me | Theorems.hex_b5.hex_20.Thm_GlobalTheory_MemN_GoodEx_pow_primeToPart
-- name    : GlobalTheory.MemN.GoodEx.pow_primeToPart
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:58.961762+00:00
-- url     : https://prove2.me/theorems/b5207413-2277-547d-90e4-f86dc05d18fa
-- title:
--   Good Ex: pow prime To Part
-- statement:
--   The Good Ex construction uses the pow prime To Part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L130-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L130-L145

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

theorem GlobalTheory.MemN.GoodEx.pow_primeToPart {M : Type*} [Monoid M] {l : ℕ} (hl : l.Prime) {x : M} (hx : IsOfFinOrder x) :
    ∃ a, primeToPart l x ^ l ^ a = x ^ l ^ a := by sorry
