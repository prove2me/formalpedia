-- Prove2me | Theorems.hex_77.hex_18.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_neg
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_neg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:09:56.708228+00:00
-- url     : https://prove2.me/theorems/7718c597-e79d-5142-8a62-894ed8d4a93d
-- title:
--   Partial Deriv Eval: ev neg
-- statement:
--   The Partial Deriv Eval construction uses the ev neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L34-L35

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
variable {m n : ℕ} {a : Fin m → Pt R n d}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_neg (ha : Z0 a) (f : PS R m d) : ev a (-f) = -ev a f := by sorry
