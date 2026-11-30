-- Prove2me | Theorems.hex_6e.hex_49.Thm_Formalism_L2_FormalSeriesBounds_LogEx_NF_J
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.NF_J
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:52.577875+00:00
-- url     : https://prove2.me/theorems/6e49fe76-7cac-577c-95f0-f705a1f9b7c3
-- title:
--   Log Ex: NF J
-- statement:
--   The Log Ex construction uses the NF J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L251-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L251-L262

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

theorem Formalism.L2.FormalSeriesBounds.LogEx.NF_J {n : Fin 2} (J : Matrix (Fin d) (Fin d) (PS C 2 d))
    (hJ : (evR G.F G.const).mapMatrix (MM G) = J * (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (MM G)) :
    (evR G.F G.const).mapMatrix (NN G) * J = (evR (pt C d n) (coordinate_point_constantCoeff n)).mapMatrix (NN G) := by sorry
