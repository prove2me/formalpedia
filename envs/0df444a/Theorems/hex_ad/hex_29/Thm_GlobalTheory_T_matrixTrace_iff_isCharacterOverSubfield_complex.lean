-- Prove2me | Theorems.hex_ad.hex_29.Thm_GlobalTheory_T_matrixTrace_iff_isCharacterOverSubfield_complex
-- name    : GlobalTheory.T.matrixTrace_iff_isCharacterOverSubfield_complex
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:16:06.925416+00:00
-- url     : https://prove2.me/theorems/ad295029-0143-4271-b601-d67aecfefa93
-- title:
--   T: matrix Trace iff is Character Over Subfield complex
-- statement:
--   The T construction uses the matrix Trace iff is Character Over Subfield complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CharacterTheory/MatrixTraceIffIsCharacterOverSubfieldComplexStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CharacterTheory/MatrixTraceIffIsCharacterOverSubfieldComplexStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_MatrixTraceIffIsCharacterOverSubfieldComplex
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_AbByPOfComm
import Definitions.hex_6f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_InvariantSubspaceMobiusInverseRecEqOfFinrankLt
import Definitions.hex_41.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_MatrixTraceIffIsCharacterOverSubfieldComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.matrixTrace_iff_isCharacterOverSubfield_complex : ∀ (G : Type) [Group G] (χ : G → ℂ), (∃ (n : ℕ) (ρ : G →* GL (Fin n) ℂ), ∀ x, χ x = Matrix.trace (ρ x : Matrix (Fin n) (Fin n) ℂ)) ↔ IsChar ℂ ℂ χ := by sorry
