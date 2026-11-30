-- Prove2me | Theorems.hex_65.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_singleton
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.constant_zero_singleton
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:30:30.754311+00:00
-- url     : https://prove2.me/theorems/659a812c-1c92-5ec9-99e6-e302f6e42191
-- title:
--   Zero Point Group Law: constant zero singleton
-- statement:
--   The Zero Point Group Law construction uses the constant zero singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L42-L45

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.constant_zero_singleton {a : Pt C 2 dd} (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) : Z0 (![a] : Fin 1 → Pt C 2 dd) := by sorry
