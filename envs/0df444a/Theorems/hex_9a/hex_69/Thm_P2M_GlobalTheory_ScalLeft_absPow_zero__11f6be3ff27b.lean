-- Prove2me | Theorems.hex_9a.hex_69.Thm_P2M_GlobalTheory_ScalLeft_absPow_zero__11f6be3ff27b
-- name    : P2M_GlobalTheory_ScalLeft_absPow_zero__11f6be3ff27b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:10:01.223769+00:00
-- url     : https://prove2.me/theorems/9a697e52-54c2-501f-b3f5-23de5e4f580d
-- title:
--   P2 M Global Theory Scal Left abs Pow zero  11f6be3ff27b: P2 M Global Theory Scal Left abs Pow zero  11f6be3ff27b
-- statement:
--   The P2 M Global Theory Scal Left abs Pow zero  11f6be3ff27b construction uses the P2 M Global Theory Scal Left abs Pow zero  11f6be3ff27b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L178-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialLeft.lean#L178-L179

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ScalLeft
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ScalLeft_absPow_zero__11f6be3ff27b (x : kˣ) : absPow k 0 x = 1 := by sorry

alias «GlobalTheory».«ScalLeft».«absPow_zero'» := P2M_GlobalTheory_ScalLeft_absPow_zero__11f6be3ff27b
