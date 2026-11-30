-- Prove2me | Theorems.hex_a6.hex_85.Thm_GlobalTheory_MemN_GoodEx_exists_isGood
-- name    : GlobalTheory.MemN.GoodEx.exists_isGood
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:50:54.498274+00:00
-- url     : https://prove2.me/theorems/a68552cf-e8b4-5b44-8ac7-3f0b542c570a
-- title:
--   Good Ex: exists is Good
-- statement:
--   The Good Ex construction uses the exists is Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L310-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPrimeWindow.lean#L310-L370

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

theorem GlobalTheory.MemN.GoodEx.exists_isGood (hg4 : g % 4 = 1) {N : ℕ} (hN : 8 ≤ N) {PP : Type} [Nontrivial PP] (T : PP → Finset (ZMod g)ˣ)
    (hT : ∀ v, (T v).card + 1 < g) :
    ∃ f : PP → (ZMod g)[X], ∀ (J : Type) (χ : PP → J → (ZMod g)ˣ), (∀ v j, χ v j ∈ T v) → IsGood N g f χ := by sorry
