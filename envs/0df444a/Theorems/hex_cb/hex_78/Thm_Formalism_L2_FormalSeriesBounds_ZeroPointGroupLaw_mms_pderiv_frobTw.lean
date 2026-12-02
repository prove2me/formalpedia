-- Prove2me | Theorems.hex_cb.hex_78.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mms_pderiv_frobTw
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_pderiv_frobTw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:04:06.786598+00:00
-- url     : https://prove2.me/theorems/cb78c381-e3ef-5016-9dac-c9854495ed9e
-- title:
--   Zero Point Group Law: mms pderiv frob Tw
-- statement:
--   The Zero Point Group Law construction uses the mms pderiv frob Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L143-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L143-L154

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_pderiv_frobTw {σ : Type} {c : MvPowerSeries σ C} (hc : IntS V c) (s : σ) :
    MMS V (MvPowerSeries.pderiv C s (frobTw V.l c)) := by sorry
