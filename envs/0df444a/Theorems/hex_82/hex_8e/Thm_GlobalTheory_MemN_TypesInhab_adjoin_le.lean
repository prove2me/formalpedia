-- Prove2me | Theorems.hex_82.hex_8e.Thm_GlobalTheory_MemN_TypesInhab_adjoin_le
-- name    : GlobalTheory.MemN.TypesInhab.adjoin_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:06:45.186666+00:00
-- url     : https://prove2.me/theorems/828eb9b1-bff7-5a5c-94c9-086157f94ac6
-- title:
--   Types Inhab: adjoin le
-- statement:
--   The Types Inhab construction uses the adjoin le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L305-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficients.lean#L305-L313

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharpoly
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.TypesInhab

theorem GlobalTheory.MemN.TypesInhab.adjoin_le (B : Base) : ∀ z ∈ IntermediateField.adjoin ℚ
    {Complex.exp (2 * Real.pi * Complex.I / (B.toPre.restRowsFiniteGroupCard : ℕ))}, z ∈ (B.LL0.toSubfield.map B.embLL).toSubring := by sorry
