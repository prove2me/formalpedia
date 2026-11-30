-- Prove2me | Theorems.hex_7a.hex_bb.Thm_Formalism_L2_FormalSeriesBounds_LogEx_group_law_jacobian_factor
-- name    : Formalism.L2.FormalSeriesBounds.LogEx.group_law_jacobian_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:25:29.549294+00:00
-- url     : https://prove2.me/theorems/7abba7aa-7501-5be6-9a2e-e53b138293f9
-- title:
--   Log Ex: group law jacobian factor
-- statement:
--   The Log Ex construction uses the group law jacobian factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L245-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L245-L249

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

theorem Formalism.L2.FormalSeriesBounds.LogEx.group_law_jacobian_factor : (evR G.F G.const).mapMatrix (MM G) = Jx G * (evR (pt C d 0) (coordinate_point_constantCoeff 0)).mapMatrix (MM G) := by sorry
