-- Prove2me | Theorems.hex_c0.hex_e9.Thm_GlobalTheory_T_tensorPowerFirstFactorAdjoinFinset_fg_over_first
-- name    : GlobalTheory.T.tensorPowerFirstFactorAdjoinFinset_fg_over_first
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:46.526303+00:00
-- url     : https://prove2.me/theorems/c0e9ff2d-5117-570c-98a8-962c35115cdf
-- title:
--   T: tensor Power First Factor Adjoin Finset fg over first
-- statement:
--   The T construction uses the tensor Power First Factor Adjoin Finset fg over first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetFgOverFirstStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorPowerFirstFactorAdjoinFinsetFgOverFirstStatement.lean#L8-L9

import Mathlib
import Definitions.hex_29.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetFgOverFirst
import Mathlib
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstAndFinite
import Definitions.hex_f6.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPowerFirstFactorAdjoinFinsetFgOverFirstStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tensorPowerFirstFactorAdjoinFinset_fg_over_first : ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (k : ℕ) (F : Finset A), ∃ F' : Finset (firstAndFinite R A k F), Algebra.adjoin R (Set.range (firstIncl R A k F) ∪ (F' : Set (firstAndFinite R A k F))) = ⊤ := by sorry
