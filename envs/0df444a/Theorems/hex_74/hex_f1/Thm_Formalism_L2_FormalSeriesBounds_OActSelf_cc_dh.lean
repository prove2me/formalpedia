-- Prove2me | Theorems.hex_74.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_cc_dh
-- name    : Formalism.L2.FormalSeriesBounds.OActSelf.cc_dh
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:15:57.891723+00:00
-- url     : https://prove2.me/theorems/74f12d5d-004b-48c8-a6ec-a6e6d934756b
-- title:
--   OAct Self: cc dh
-- statement:
--   The OAct Self construction uses the cc dh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSelf.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSelf.lean#L21-L32

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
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
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.OActSelf.cc_dh (Y : FBChart C V O dd) (i : Fin dd) : constantCoeff (pderiv C ((1 : Fin 2), i) Y.h) = 0 := by sorry
