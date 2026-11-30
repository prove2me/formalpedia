-- Prove2me | Theorems.hex_62.hex_2e.Thm_GlobalTheory_FlagModulus_killing_eq_sup
-- name    : GlobalTheory.FlagModulus.killing_eq_sup
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:20:08.919954+00:00
-- url     : https://prove2.me/theorems/622e2f8c-9cf9-55ad-91cb-12b2d4e05394
-- title:
--   Flag Modulus: killing eq sup
-- statement:
--   The Flag Modulus construction uses the killing eq sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L170-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean#L170-L209

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
import Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagModulus
variable {n : ℕ}
variable {r : ℕ} {F : ℕ → Submodule ℂ (Fin n → ℂ)} {N : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}

theorem GlobalTheory.FlagModulus.killing_eq_sup (hF : Monotone F)
    (hN : ∀ X, X ∈ N ↔ ∀ s, s < r → ∀ y ∈ F (s + 1), X *ᵥ y ∈ F s) {k : ℕ} (hk : k < r) :
    killing N (F k) = killing N (F (k + 1)) ⊔ homSub (F k) (F k) := by sorry
