-- Prove2me | Theorems.hex_77.hex_2f.Thm_GlobalTheory_PsCo_PcEF_norm_irreducibleCharacter_unitaryMaxCompact_eq_one
-- name    : GlobalTheory.PsCo.PcEF.norm_irreducibleCharacter_unitaryMaxCompact_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:50:37.345865+00:00
-- url     : https://prove2.me/theorems/772f6c48-b2ba-5932-a9a5-1f8145a5150d
-- title:
--   Pc EF: norm irreducible Character unitary Max Compact eq one
-- statement:
--   The Pc EF construction uses the norm irreducible Character unitary Max Compact eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormIrreducibleCharacterUnitaryMaxCompactEqOne.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormIrreducibleCharacterUnitaryMaxCompactEqOne.lean#L13-L35

import Mathlib
import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_f4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCharFnAndIsPseudoCoeffOfCompact
import Definitions.hex_72.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIrreducibleCharacterUnitaryMaxCompactEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism.REAL (KG toMK muK)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF

theorem GlobalTheory.PsCo.PcEF.norm_irreducibleCharacter_unitaryMaxCompact_eq_one : SchurOne := by sorry
