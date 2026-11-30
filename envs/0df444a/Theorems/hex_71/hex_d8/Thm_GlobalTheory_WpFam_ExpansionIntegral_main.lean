-- Prove2me | Theorems.hex_71.hex_d8.Thm_GlobalTheory_WpFam_ExpansionIntegral_main
-- name    : GlobalTheory.WpFam.ExpansionIntegral.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:24:13.23569+00:00
-- url     : https://prove2.me/theorems/71d8f465-eee0-5e2e-ba29-9e4e59937d94
-- title:
--   Expansion Integral: main
-- statement:
--   The Expansion Integral construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassTorsionQExpansionIntegral.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeierstrassTorsionQExpansionIntegral.lean#L16-L28

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralWeierstrassTorsionQCoefficientsStatement
import Definitions.hex_5c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassDivisionValueQExpansionStatement
import Definitions.hex_29.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionNormalizedDerivWeierstrassPTorsionStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastBasicPropertiesStatement
import Definitions.hex_d0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeierstrassTorsionQExpansionIntegral
import Theorems.hex_9c.hex_19.Thm_GlobalTheory_SzRules_main
import Theorems.hex_9c.hex_0a.Thm_GlobalTheory_WpFam_AddCharZMod_main
import Theorems.hex_95.hex_60.Thm_GlobalTheory_WpFam_DerivExpansion_main
import Theorems.hex_b0.hex_fa.Thm_GlobalTheory_WpFam_ExpansionB_main
import Theorems.hex_c0.hex_8b.Thm_GlobalTheory_WpFam_RowsSummed_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Matrix ModularForm ComplexConjugate
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.LatVal ReciprocityTheory.ChartRestriction.L1 Formalism.L2.Th1.F
open GlobalTheory GlobalTheory.WpFam GlobalTheory.WpFam.ExpansionIntegral

theorem GlobalTheory.WpFam.ExpansionIntegral.main : ∀ (l : ℕ) [Fact l.Prime] (lam : algebraicClosure ℚ ℂ →+* ℂ_[l]) (N : ℕ) [NeZero N] (M : ℕ)
    (x : Fin 2 → ZMod N), ¬ l ∣ M → M • x = 0 → x ≠ 0 →
    QAll (Sz l lam 0) N (wB N x) ∧ QAll (Sz l lam 0) N (wpd N x) := by sorry
