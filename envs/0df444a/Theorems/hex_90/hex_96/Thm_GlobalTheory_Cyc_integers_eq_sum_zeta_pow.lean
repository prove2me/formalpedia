-- Prove2me | Theorems.hex_90.hex_96.Thm_GlobalTheory_Cyc_integers_eq_sum_zeta_pow
-- name    : GlobalTheory.Cyc.integers_eq_sum_zeta_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T12:34:56.669838+00:00
-- url     : https://prove2.me/theorems/9096569d-cd67-4191-a57e-7eb3a2f26d07
-- title:
--   Cyc: integers eq sum zeta pow
-- statement:
--   The Cyc construction uses the integers eq sum zeta pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegersEqSumZetaPow.lean#L207-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegersEqSumZetaPow.lean#L207-L272

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormMemCyclotomicLayerPrimeRpowStatement
import Definitions.hex_4b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPrimitiveRootPrimePowSubOnePadicComplexStatement
import Definitions.hex_f0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersEqSumZetaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc Polynomial
open GlobalTheory.Cyc.IntBasis

theorem GlobalTheory.Cyc.integers_eq_sum_zeta_pow : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (i : ℕ), 2 ≤ i → ∀ ζ : Om l, IsPrimitiveRoot ζ (l ^ i) → (∀ x : Om l, x ∈ Ks K i → ‖x‖ ≤ 1 → ∃ y : Fin l → Om l, (∀ a, y a ∈ Ks K (i - 1) ∧ ‖y a‖ ≤ 1) ∧ x = ∑ a : Fin l, ζ ^ (a : ℕ) * y a) ∧ ∀ y : Fin l → Om l, (∀ a, y a ∈ Ks K (i - 1)) → ∑ a : Fin l, ζ ^ (a : ℕ) * y a = 0 → ∀ a, y a = 0 := by sorry
