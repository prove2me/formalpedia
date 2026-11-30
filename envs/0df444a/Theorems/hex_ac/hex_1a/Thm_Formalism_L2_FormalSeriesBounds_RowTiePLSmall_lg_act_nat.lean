-- Prove2me | Theorems.hex_ac.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_lg_act_nat
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePLSmall.lg_act_nat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:36:55.649547+00:00
-- url     : https://prove2.me/theorems/ac1af2c1-f9ae-534d-806c-3d9f1f532b3c
-- title:
--   Row Tie PLSmall: lg act nat
-- statement:
--   The Row Tie PLSmall construction uses the lg act nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmall.lean#L90-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLSmall.lean#L90-L107

import Definitions.hex_a6.hex_bb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmallCv
import Definitions.hex_fd.hex_db.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLSmall
import Theorems.hex_3a.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_TendsS_ev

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
open Formalism.L2.FormalSeriesBounds.RowTiePLSmall
open PartialDerivEval RowTiePE0 RowTiePProj
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePLSmall.lg_act_nat (Y : FBChart C V O dd) (k : ℕ) (i : Fin dd) :
    ev ![Y.B.A.act (k : O)] (Y.lg i) = MvPowerSeries.C (k : C) * Y.lg i := by sorry
