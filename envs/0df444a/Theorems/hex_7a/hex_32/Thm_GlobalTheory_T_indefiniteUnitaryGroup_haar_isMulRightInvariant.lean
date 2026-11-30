-- Prove2me | Theorems.hex_7a.hex_32.Thm_GlobalTheory_T_indefiniteUnitaryGroup_haar_isMulRightInvariant
-- name    : GlobalTheory.T.indefiniteUnitaryGroup_haar_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:27:25.538366+00:00
-- url     : https://prove2.me/theorems/7a32ba76-2fa4-564a-a1e6-6b2ce8b0e0ab
-- title:
--   T: indefinite Unitary Group haar is Mul Right Invariant
-- statement:
--   The T construction uses the indefinite Unitary Group haar is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryGroupHaarIsMulRightInvariantStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndefiniteUnitaryGroupHaarIsMulRightInvariantStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariant
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_28.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryGroupHaarIsMulRightInvariantStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.indefiniteUnitaryGroup_haar_isMulRightInvariant : ∀ (n : ℕ) (ε : Fin n → Bool) (μ : Measure (UJ ε)) [μ.IsHaarMeasure], μ.IsMulRightInvariant := by sorry
