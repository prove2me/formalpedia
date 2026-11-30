-- Prove2me | Theorems.hex_bd.hex_83.Thm_UpperTheory_columnExact_zero_of_totalExact_of_vertical_zero
-- name    : UpperTheory.columnExact_zero_of_totalExact_of_vertical_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:18.175974+00:00
-- url     : https://prove2.me/theorems/bd834c3d-43ab-5a75-b804-237c126314ea
-- title:
--   Upper Theory: column Exact zero of total Exact of vertical zero
-- statement:
--   The Upper Theory construction uses the column Exact zero of total Exact of vertical zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ColumnExactZeroOfTotalExactOfVerticalZero.lean#L32-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ColumnExactZeroOfTotalExactOfVerticalZero.lean#L32-L75

import Mathlib
import Definitions.hex_5b.hex_30.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceRes
import Definitions.hex_47.hex_06.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ColumnExactZeroOfTotalExactOfVerticalZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut UpperTheory.Et.Prd
open UpperTheory.ExtensionByZero

theorem UpperTheory.columnExact_zero_of_totalExact_of_vertical_zero :
    ∀ (C C' : DC) (Φ : C.Hom C'), (∀ s x, C.δ 0 s x = 0) → (∀ s x, C'.δ 0 s x = 0) → Φ.TotEx → Φ.ColEx 0 := by sorry
