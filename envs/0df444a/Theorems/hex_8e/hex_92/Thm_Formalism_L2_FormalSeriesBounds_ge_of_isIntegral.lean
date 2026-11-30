-- Prove2me | Theorems.hex_8e.hex_92.Thm_Formalism_L2_FormalSeriesBounds_ge_of_isIntegral
-- name    : Formalism.L2.FormalSeriesBounds.ge_of_isIntegral
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T00:30:52.326522+00:00
-- url     : https://prove2.me/theorems/8e925729-11b1-4ab6-a567-1a49499b5248
-- title:
--   Formal Series Bounds: ge of is Integral
-- statement:
--   The Formal Series Bounds construction uses the ge of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieLab.lean#L16-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieLab.lean#L16-L88

import Definitions.hex_d4.hex_73.Def_Formalism_LocalToGlobal_CharacterGerms_HostTraceIdentity
import Definitions.hex_05.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePEmbIntSt
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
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
open Formalism.IncomingBounds Formalism.L2.Pj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ

theorem Formalism.L2.FormalSeriesBounds.ge_of_isIntegral {C : Type} [Field C] (V : VF C) {x : C} (hx : IsIntegral ℤ x) : V.Ge 0 x := by sorry
