-- Prove2me | Theorems.hex_75.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_ZeroAxisEmbedding_constant_zero_multiplication_pair
-- name    : Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.constant_zero_multiplication_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:35.027404+00:00
-- url     : https://prove2.me/theorems/755c7563-63f6-57e6-a2f1-27d02e74e507
-- title:
--   Zero Axis Embedding: constant zero multiplication pair
-- statement:
--   The Zero Axis Embedding construction uses the constant zero multiplication pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L122-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroMultiplicationPair.lean#L122-L125

import Definitions.hex_3f.hex_0d.Def_Formalism_LocalToGlobal_CharacterGerms_FirstVanishingCore
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_1d.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.ZeroAxisEmbedding.constant_zero_multiplication_pair (Y : FBChart C V O dd) : Z0 (![M2 Y, pt C dd 1] : Fin 2 → Pt C 2 dd) := by sorry
