-- Prove2me | Theorems.hex_75.hex_c8.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_mms_frobTw_sub
-- name    : Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_frobTw_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:14:53.663053+00:00
-- url     : https://prove2.me/theorems/75c8e241-28ff-5f0e-bc34-64bd4bd6dba9
-- title:
--   Zero Point Group Law: mms frob Tw sub
-- statement:
--   The Zero Point Group Law construction uses the mms frob Tw sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L263-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroFirstThenZero.lean#L263-L271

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

theorem Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_frobTw_sub {σ : Type} {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : IntS V g) :
    MMS V (frobTw V.l (f - g) - (frobTw V.l f - frobTw V.l g)) := by sorry
