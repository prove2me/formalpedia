-- Prove2me | Theorems.hex_5c.hex_41.Thm_Formalism_L2_FormalSeriesBounds_LogEx_F_0P
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.F_0P
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:14:03.151096+00:00
-- url     : https://prove2.me/theorems/5c41cd5d-c069-5199-ab36-370b8ad5f478
-- title:
--   Log Ex: F 0 P
-- statement:
--   The Log Ex construction uses the F 0 P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L75-L86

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

theorem Formalism.L2.FormalSeriesBounds.LogEx.F_0P {n : ℕ} (P : Pt C n d) (hP : ∀ j, constantCoeff (P j) = 0) (a : Fin d) :
    ev ![0, P] (G.F a) = P a := by sorry
