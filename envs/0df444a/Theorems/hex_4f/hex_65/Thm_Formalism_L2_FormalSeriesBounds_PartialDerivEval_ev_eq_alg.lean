-- Prove2me | Theorems.hex_4f.hex_65.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_eq_alg
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_eq_alg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:53:44.442742+00:00
-- url     : https://prove2.me/theorems/4f6513c1-db61-59d4-be9e-1d56d51c636f
-- title:
--   Partial Deriv Eval: ev eq alg
-- statement:
--   The Partial Deriv Eval construction uses the ev eq alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L22-L24

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {R : Type} [CommRing R] {d : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_eq_alg {m n : ℕ} {a : Fin m → Pt R n d} (ha : Z0 a) (f : PS R m d) :
    ev a f = substAlgHom (R := R) (hasSubst_ev ha) f := by sorry
