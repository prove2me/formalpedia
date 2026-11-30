-- Prove2me | Theorems.hex_9b.hex_b4.Thm_GlobalTheory_ScalRight_modExp_bool_true
-- name    : GlobalTheory.ScalRight.modExp_bool_true
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:36:37.237122+00:00
-- url     : https://prove2.me/theorems/9bb45bdf-8b9c-58ef-98ed-ac08212002ec
-- title:
--   Scal Right: mod Exp bool true
-- statement:
--   The Scal Right construction uses the mod Exp bool true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetCharacteristicPolynomialRight.lean#L75-L76

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_6b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetCharacteristicPolynomialRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.ScalRight

theorem GlobalTheory.ScalRight.modExp_bool_true (n : Bool → ℕ) : modExp (fun j : Bool => Fin (n j)) true = -(n false : ℤ) := by sorry
