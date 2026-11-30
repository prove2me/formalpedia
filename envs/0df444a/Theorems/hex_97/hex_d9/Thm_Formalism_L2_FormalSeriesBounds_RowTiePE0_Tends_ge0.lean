-- Prove2me | Theorems.hex_97.hex_d9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_Tends_ge0
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.Tends.ge0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:45:44.810254+00:00
-- url     : https://prove2.me/theorems/97d9eebc-7f50-4cff-b909-ca61ceafb680
-- title:
--   Tends: ge0
-- statement:
--   The Tends construction uses the ge0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/CoeffSubstEqSum.lean#L167-L170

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
variable {C : Type} [Field C] {V : VF C}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.Tends.ge0 {s : ℕ → C} {x : C} (h : Tends V s x) (hs : ∀ n, V.Ge 0 (s n)) : V.Ge 0 x := by sorry
