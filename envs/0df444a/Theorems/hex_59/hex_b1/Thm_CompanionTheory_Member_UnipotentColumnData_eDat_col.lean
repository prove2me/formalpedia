-- Prove2me | Theorems.hex_59.hex_b1.Thm_CompanionTheory_Member_UnipotentColumnData_eDat_col
-- name    : CompanionTheory.Member.UnipotentColumnData.eDat_col
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T18:53:53.117643+00:00
-- url     : https://prove2.me/theorems/59b14a34-dc5f-4753-82da-fb8412cc70e3
-- title:
--   Unipotent Column Data: e Dat col
-- statement:
--   The Unipotent Column Data construction uses the e Dat col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L294-L302
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L294-L302

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_12.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.UnipotentColumnData
variable {g : ℕ} [Fact g.Prime]

theorem CompanionTheory.Member.UnipotentColumnData.eDat_col {N : ℕ} (s k : ℕ) (hc : s + k < N) (P : Mt g N → Prop) (φ : Mt g N → ZMod g)
    (ψ : AddChar (ZMod g) ℂ)
    (hP : ∀ M, P M ↔ IsUniUp M ∧ ∀ a, s ≤ a → a < s + k → entN M a (s + k) = 0)
    (h1 : P 1) (hmul : ∀ M M', P M → P M' → P (M * M'))
    (hφ : ∀ M M', P M → P M' → φ (M * M') = φ M + φ M') :
    eDat g N P φ ψ * eDat g N P φ ψ = eDat g N P φ ψ ∧
      (eDat g N P φ ψ).coeff 1 = (g : ℂ) ^ k * ((g : ℂ) ^ (N * (N - 1) / 2))⁻¹ := by sorry
