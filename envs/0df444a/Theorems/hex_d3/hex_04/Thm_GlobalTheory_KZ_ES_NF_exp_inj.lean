-- Prove2me | Theorems.hex_d3.hex_04.Thm_GlobalTheory_KZ_ES_NF_exp_inj
-- name    : GlobalTheory.KZ.ES.NF.exp_inj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:43:04.967468+00:00
-- url     : https://prove2.me/theorems/d3047d9b-4d7f-47b1-8b0c-08f6c16140af
-- title:
--   NF: exp inj
-- statement:
--   The NF construction uses the exp inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNumberFieldExpansionCoeffs.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNumberFieldExpansionCoeffs.lean#L9-L10

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldExpansionCoeffs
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
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.NF
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.NF.exp_inj (X : Tower Ω ε) : Function.Injective X.exp := by sorry
