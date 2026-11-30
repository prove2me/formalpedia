-- Prove2me | Theorems.hex_cd.hex_9f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_ev
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_ev
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:52:48.870298+00:00
-- url     : https://prove2.me/theorems/cd9f72be-aa3f-44ce-8830-c78cd04315c8
-- title:
--   Partial Deriv Eval: int S ev
-- statement:
--   The Partial Deriv Eval construction uses the int S ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L152-L155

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
variable {C : Type} [Field C] {V : VF C} {τ : Type}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_ev {d m n : ℕ} {a : Fin m → Pt C n d} (ha : Z0 a) (hi : ∀ k i, IntS V (a k i)) {f : PS C m d}
    (hf : IntS V f) : IntS V (ev a f) := by sorry
