-- Prove2me | Theorems.hex_b6.hex_4b.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_ord_one_of_const
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.ord_one_of_const
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:16:00.867066+00:00
-- url     : https://prove2.me/theorems/b64bfb4b-234e-509f-879e-7380d12c4996
-- title:
--   Row Tie PE0: ord one of const
-- statement:
--   The Row Tie PE0 construction uses the ord one of const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L290-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L290-L298

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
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
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.ord_one_of_const {f : MvPowerSeries σ C} (hf : constantCoeff f = 0) : Ord 1 f := by sorry
