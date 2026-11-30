-- Prove2me | Theorems.hex_d7.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_eval_pair
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_eval_pair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:52:47.776975+00:00
-- url     : https://prove2.me/theorems/d70bf4e1-5c89-517b-bf9a-227c48febfcf
-- title:
--   Partial Deriv Eval: pderiv eval pair
-- statement:
--   The Partial Deriv Eval construction uses the pderiv eval pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L65-L70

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

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_eval_pair {a : Fin 2 → Pt R n d} (ha : Z0 a) (f : PS R 2 d) (q : Fin n × Fin d) :
    pderiv R q (ev a f) = ∑ j, ev a (pderiv R ((0 : Fin 2), j) f) * pderiv R q (a 0 j) +
      ∑ j, ev a (pderiv R ((1 : Fin 2), j) f) * pderiv R q (a 1 j) := by sorry
