-- Prove2me | Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.eval_points_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:53:59.40706+00:00
-- url     : https://prove2.me/theorems/56265c09-f885-4503-bb58-cd383c6ce93e
-- title:
--   Partial Deriv Eval: eval points two
-- statement:
--   The Partial Deriv Eval construction uses the eval points two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L72-L79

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

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.eval_points_two (f : PS R 2 d) : ev (n := 2) ![pt R d 0, pt R d 1] f = f := by sorry
