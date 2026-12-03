-- Prove2me | Theorems.hex_8d.hex_87.Thm_Formalism_L2_FormalSeriesBounds_germIIM_holds
-- name    : Formalism.L2.FormalSeriesBounds.germIIM_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T03:48:20.460203+00:00
-- url     : https://prove2.me/theorems/8d8711d7-1791-5eb2-8ebf-07af23be4179
-- title:
--   Formal Series Bounds: germ IIM holds
-- statement:
--   The Formal Series Bounds construction uses the germ IIM holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqM2.lean#L217-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePCEqM2.lean#L217-L234

import Definitions.hex_6f.hex_30.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqDer
import Definitions.hex_41.hex_c0.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqM2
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
open PartialDerivEval
open RowTiePCEqM
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.germIIM_holds (Y : FBChart C V O dd) : GermIIMSt Y := by sorry
