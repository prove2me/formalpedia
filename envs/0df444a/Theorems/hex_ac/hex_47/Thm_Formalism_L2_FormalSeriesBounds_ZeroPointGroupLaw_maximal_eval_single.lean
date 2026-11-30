-- Prove2me | Theorems.hex_ac.hex_47.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_maximal_eval_single
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.maximal_eval_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:14:52.806027+00:00
-- url     : https://prove2.me/theorems/ac47a8e7-6b6e-5b2b-8cae-5822ba13120b
-- title:
--   Zero Point Group Law: maximal eval single
-- statement:
--   The Zero Point Group Law construction uses the maximal eval single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L288-L290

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
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.maximal_eval_single {a : Pt C 2 dd} (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (ha : ∀ i, IntS V (a i))
    {f : PS C 1 dd} (hf : MMS V f) : MMS V (ev (n := 2) ![a] f) := by sorry
