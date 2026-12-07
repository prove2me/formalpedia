-- Prove2me | Theorems.hex_7e.hex_85.Thm_GlobalTheory_T_lowerUnipotent_hasRationalWeilOperator_quadraticChar
-- name    : GlobalTheory.T.lowerUnipotent_hasRationalWeilOperator_quadraticChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:03:00.291477+00:00
-- url     : https://prove2.me/theorems/7e8504c5-e2d0-559e-903f-92675b8d0423
-- title:
--   T: lower Unipotent has Rational Weil Operator quadratic Char
-- statement:
--   The T construction uses the lower Unipotent has Rational Weil Operator quadratic Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerUnipotentHasRationalWeilOperatorQuadraticChStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowerUnipotentHasRationalWeilOperatorQuadraticChStatement.lean#L8-L10

import Mathlib
import Definitions.hex_5e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticCh
import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_36.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticChStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lowerUnipotent_hasRationalWeilOperator_quadraticChar : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (b : Matrix κ κ F), bᵀ = b →
    HasOp ψ (Matrix.fromBlocks 1 0 b 1) := by sorry
