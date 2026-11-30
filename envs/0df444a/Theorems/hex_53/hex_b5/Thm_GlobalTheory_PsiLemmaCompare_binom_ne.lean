-- Prove2me | Theorems.hex_53.hex_b5.Thm_GlobalTheory_PsiLemmaCompare_binom_ne
-- name    : GlobalTheory.PsiLemmaCompare.binom_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:10:49.577112+00:00
-- url     : https://prove2.me/theorems/53b591d2-8d2b-4dd2-9c2a-6b66f392fc86
-- title:
--   Psi Lemma Compare: binom ne
-- statement:
--   The Psi Lemma Compare construction uses the binom ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CyclotomicExistsIff.lean#L195-L199

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]

theorem GlobalTheory.PsiLemmaCompare.binom_ne (t : ℤ_[l]) (h : FrobeniusBinomialReduction.red k l t ≠ 0) : FrobeniusBinomialReduction.binomPow k l t - 1 ≠ 0 := by sorry
