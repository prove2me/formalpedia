-- Prove2me | Theorems.hex_88.hex_71.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_actCv_lg
-- name    : Formalism.L2.FormalSeriesBounds.OActSelf.actCv_lg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:16:55.451399+00:00
-- url     : https://prove2.me/theorems/88712515-3c5a-4c64-b0f6-3afdafc94aec
-- title:
--   OAct Self: act Cv lg
-- statement:
--   The OAct Self construction uses the act Cv lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSelf.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSelf.lean#L70-L80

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
variable (Y : FBChart C V O dd) (β : O) {γ : Fin dd → PowerSeries C} (hγ : IsCv V γ)
include hγ

theorem Formalism.L2.FormalSeriesBounds.OActSelf.actCv_lg (i : Fin dd) :
    alongCv (actCv Y β γ) (un1 (Y.lg i)) = ∑ j, linM (Y.B.A.act β) i j • alongCv γ (un1 (Y.lg j)) := by sorry
