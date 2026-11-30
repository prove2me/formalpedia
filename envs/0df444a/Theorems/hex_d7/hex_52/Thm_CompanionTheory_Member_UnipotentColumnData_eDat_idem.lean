-- Prove2me | Theorems.hex_d7.hex_52.Thm_CompanionTheory_Member_UnipotentColumnData_eDat_idem
-- name    : CompanionTheory.Member.UnipotentColumnData.eDat_idem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:19:28.564065+00:00
-- url     : https://prove2.me/theorems/d75209b5-6cd2-51d8-adb0-76c0fe16b88d
-- title:
--   Unipotent Column Data: e Dat idem
-- statement:
--   The Unipotent Column Data construction uses the e Dat idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L84-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerJacquetIdempotentsPropertiesPrimeField.lean#L84-L139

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

theorem CompanionTheory.Member.UnipotentColumnData.eDat_idem {N : ℕ} (P : Mt g N → Prop) (φ : Mt g N → ZMod g) (ψ : AddChar (ZMod g) ℂ)
    (h1 : P 1) (hmul : ∀ M M', P M → P M' → P (M * M'))
    (hφ : ∀ M M', P M → P M' → φ (M * M') = φ M + φ M') :
    eDat g N P φ ψ * eDat g N P φ ψ = eDat g N P φ ψ ∧
      (eDat g N P φ ψ).coeff 1 =
        ((Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card : ℂ)⁻¹ := by sorry
