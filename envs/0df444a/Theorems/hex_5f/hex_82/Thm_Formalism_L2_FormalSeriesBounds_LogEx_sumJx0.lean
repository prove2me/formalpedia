-- Prove2me | Theorems.hex_5f.hex_82.Thm_Formalism_L2_FormalSeriesBounds_LogEx_sumJx0
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.sumJx0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T05:11:30.264214+00:00
-- url     : https://prove2.me/theorems/5f82eb5e-c291-59eb-ba65-f69fbacfc738
-- title:
--   Log Ex: sum Jx0
-- statement:
--   The Log Ex construction uses the sum Jx0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L305-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L305-L307

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {d : ℕ} (G : FGLaw C d)

theorem Formalism.L2.FormalSeriesBounds.LogEx.sumJx0 (f : Fin d → PS C 1 d) (l : Fin d) :
    ∑ b, f b * ev (n := 1) ![pt C d 0, 0] (pderiv C ((0 : Fin 2), l) (G.F b)) = f l := by sorry
