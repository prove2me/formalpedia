-- Prove2me | Theorems.hex_87.hex_d2.Thm_GlobalTheory_BertiniNoether_gauss_extension_unique_of_gauss
-- name    : GlobalTheory.BertiniNoether.gauss_extension_unique_of_gauss
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:01:06.864802+00:00
-- url     : https://prove2.me/theorems/87d2f89f-8d99-52fd-aa9f-fa08b2cba9cf
-- title:
--   Bertini Noether: gauss extension unique of gauss
-- statement:
--   The Bertini Noether construction uses the gauss extension unique of gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussExtensionUniqueOfGauss.lean#L14-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GaussExtensionUniqueOfGauss.lean#L14-L49

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_88.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMonicIrreducibleIntegralPrimitiveElement
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubringNoMonicFactorisationSpecialisation
import Definitions.hex_37.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsetPrimesMemValuationSubringOver
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringLeOfResidueIndependent
import Definitions.hex_ae.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionCoeffMemNonunits
import Definitions.hex_69.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaussExtensionUniqueOfGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.BertiniNoether

theorem GlobalTheory.BertiniNoether.gauss_extension_unique_of_gauss : ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] {L : Type} [Field L] [Algebra F L] (t : L), Transcendental F t → FiniteDimensional (IntermediateField.adjoin F {t}) L → ∃ S : Finset ℕ, ∀ q : ℕ, q.Prime → q ∉ S → ∀ V : ValuationSubring F, ((q : ℕ) : F) ∈ V.nonunits → ∀ W₁ W₂ : ValuationSubring L, Gauss t V W₁ → Gauss t V W₂ → W₁ = W₂ := by sorry
