-- Prove2me | Theorems.hex_a6.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PairPointEvaluation_linear_part_unit_frobenius
-- name    : Formalism.L2.FormalSeriesBounds.PairPointEvaluation.linear_part_unit_frobenius
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:14:32.039506+00:00
-- url     : https://prove2.me/theorems/a60b406d-047f-5e96-a1d0-be1dd7331f6f
-- title:
--   Pair Point Evaluation: linear part unit frobenius
-- statement:
--   The Pair Point Evaluation construction uses the linear part unit frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearPartUnitFrobenius.lean#L146-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearPartUnitFrobenius.lean#L146-L152

import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
import Theorems.hex_dd.hex_01.Thm_ReciprocityTheory_PGsh_Up_u1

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
open Formalism.L2.FormalSeriesBounds.PairPointEvaluation
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PairPointEvaluation.linear_part_unit_frobenius (Y : FBChart C V O dd) {w : Fin dd → C} (hw : ∀ i, V.Ge 0 (w i)) : FrobX V (zl w Y.u1) := by sorry
