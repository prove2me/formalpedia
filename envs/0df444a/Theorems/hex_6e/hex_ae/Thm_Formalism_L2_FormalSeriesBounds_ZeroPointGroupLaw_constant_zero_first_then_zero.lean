-- Prove2me | Theorems.hex_6e.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_first_then_zero
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.constant_zero_first_then_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:01:57.842798+00:00
-- url     : https://prove2.me/theorems/6eaeb1cc-2016-57f7-9c01-3ab21eef396d
-- title:
--   Zero Point Group Law: constant zero first then zero
-- statement:
--   The Zero Point Group Law construction uses the constant zero first then zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L28-L30

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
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
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.constant_zero_first_then_zero : Z0 (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) := by sorry
