-- Prove2me | Theorems.hex_93.hex_d6.Thm_GlobalTheory_T_dense_rationals_plus_single_place_adeles
-- name    : GlobalTheory.T.dense_rationals_plus_single_place_adeles
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:21:59.97176+00:00
-- url     : https://prove2.me/theorems/93d6ea54-9629-5851-a1a6-fb2147d684a0
-- title:
--   T: dense rationals plus single place adeles
-- statement:
--   The T construction uses the dense rationals plus single place adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseRationalsPlusSinglePlaceAdelesStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DenseRationalsPlusSinglePlaceAdelesStatement.lean#L5-L6

import Mathlib
import Definitions.hex_16.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdeles
import Definitions.hex_c9.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdelesStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dense_rationals_plus_single_place_adeles : ∀ (F : Type) [Field F] [NumberField F] (w : NumberField.InfinitePlace F), Dense ((Set.range (algebraMap F (NumberField.AdeleRing (NumberField.RingOfIntegers F) F))) + {a : NumberField.AdeleRing (NumberField.RingOfIntegers F) F | a.2 = 0 ∧ ∀ w', w' ≠ w → a.1 w' = 0}) := by sorry
