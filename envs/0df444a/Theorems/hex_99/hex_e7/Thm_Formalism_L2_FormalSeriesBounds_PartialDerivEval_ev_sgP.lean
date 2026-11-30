-- Prove2me | Theorems.hex_99.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sgP
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_sgP
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:53:45.010055+00:00
-- url     : https://prove2.me/theorems/99e7d2a0-99ba-4c1e-8351-3c14296affad
-- title:
--   Partial Deriv Eval: ev sg P
-- statement:
--   The Partial Deriv Eval construction uses the ev sg P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L247-L260
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L247-L260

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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.ev_sgP (Y : FBChart C V O dd) (v : Fin dd → C) {n : ℕ} (P : Pt C n dd) (hP : ∀ j, constantCoeff (P j) = 0) :
    ev (n := n) ![P] (Y.sgP v) = -∑ i, MvPowerSeries.C (v i) * ev (n := n) ![P, 0] (pderiv C ((1 : Fin 2), i) Y.h) := by sorry
