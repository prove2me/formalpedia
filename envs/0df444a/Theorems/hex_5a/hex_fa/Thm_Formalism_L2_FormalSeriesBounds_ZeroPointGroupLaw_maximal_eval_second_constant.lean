-- Prove2me | Theorems.hex_5a.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_maximal_eval_second_constant
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.maximal_eval_second_constant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:14:51.821717+00:00
-- url     : https://prove2.me/theorems/5afa3444-8ef3-5c6f-ac45-cd96f98976fe
-- title:
--   Zero Point Group Law: maximal eval second constant
-- statement:
--   The Zero Point Group Law construction uses the maximal eval second constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L125-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L125-L141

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.maximal_eval_second_constant {g : PS C 1 dd} (hg : V.MM (MvPowerSeries.constantCoeff g)) :
    MMS V (ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (ev (n := 2) ![pt C dd 1] g)) := by sorry
