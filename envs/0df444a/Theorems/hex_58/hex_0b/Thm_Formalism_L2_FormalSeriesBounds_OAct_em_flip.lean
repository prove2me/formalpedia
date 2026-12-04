-- Prove2me | Theorems.hex_58.hex_0b.Thm_Formalism_L2_FormalSeriesBounds_OAct_em_flip
-- name    : Formalism.L2.FormalSeriesBounds.OAct.em_flip
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:32.528295+00:00
-- url     : https://prove2.me/theorems/580be25e-6700-573d-a188-8740165ccc13
-- title:
--   OAct: em flip
-- statement:
--   The OAct construction uses the em flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOAct.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOAct.lean#L54-L58

import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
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
open Formalism.L2.FormalSeriesBounds.OAct
open PartialDerivEval LogEx OActLog OActSg
variable {C : Type} [Field C]
variable {dd : ℕ}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.OAct.em_flip {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {Y : FBChart C V O dd} (p : PairData Y d I)
    (g : Fin 2) (a : ZMod d) (α : O) : p.em (1 - g) a (star α) = p.em g a α := by sorry
